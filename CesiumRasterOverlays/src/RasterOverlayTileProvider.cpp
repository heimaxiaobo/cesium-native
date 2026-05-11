#include <CesiumAsync/AsyncSystem.h>
#include <CesiumAsync/Future.h>
#include <CesiumAsync/Promise.h>
#include <CesiumAsync/IAssetAccessor.h>
#include <CesiumAsync/IAssetRequest.h>
#include <CesiumAsync/IAssetResponse.h>
#include <CesiumGeometry/Rectangle.h>
#include <CesiumGeospatial/Projection.h>
#include <CesiumGltfReader/ImageDecoder.h>
#include <CesiumRasterOverlays/CreateRasterOverlayTileProviderParameters.h>
#include <CesiumRasterOverlays/IPrepareRasterOverlayRendererResources.h>
#include <CesiumRasterOverlays/RasterOverlay.h>
#include <CesiumRasterOverlays/RasterOverlayExternals.h>
#include <CesiumRasterOverlays/RasterOverlayTile.h>
#include <CesiumRasterOverlays/RasterOverlayTileProvider.h>
#include <CesiumUtility/Assert.h>
#include <CesiumUtility/CreditReferencer.h>
#include <CesiumUtility/ErrorList.h>
#include <CesiumUtility/IntrusivePointer.h>
#include <CesiumUtility/Tracing.h>

#include <fmt/format.h>
#include <spdlog/fwd.h>
#include <spdlog/spdlog.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <memory>
#include <mutex>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

using namespace CesiumAsync;
using namespace CesiumGeometry;
using namespace CesiumGeospatial;
using namespace CesiumGltf;
using namespace CesiumGltfReader;
using namespace CesiumUtility;

namespace CesiumRasterOverlays {

using TileMd5CallbackC =
    int (*)(const char* md5, int x, int y, int z, const char* url, unsigned char* buffer, int size);

using ReplacementReadyCallback = void (*)(void* pContext, const void* data, int size);
using RequestTileReplacementAsyncCallback = void (*)(
    const char* md5,
    int x,
    int y,
    int z,
    const char* url,
    void* pContext,
    ReplacementReadyCallback callback);

namespace {

TileMd5CallbackC g_tileMd5Callback = nullptr;
RequestTileReplacementAsyncCallback g_requestAsyncCallback = nullptr;

struct AsyncReplacementContext {
  CesiumAsync::Promise<std::optional<std::vector<std::byte>>> promise;
};

void onReplacementReady(void* pContext, const void* data, int size) {
  auto* pCtx = static_cast<AsyncReplacementContext*>(pContext);
  if (data && size > 0) {
    const std::byte* pBytes = static_cast<const std::byte*>(data);
    std::vector<std::byte> buffer(pBytes, pBytes + size);
    pCtx->promise.resolve(std::move(buffer));
  } else {
    pCtx->promise.resolve(std::nullopt);
  }
  delete pCtx;
}

struct TileXYZ {
  int x = 0;
  int y = 0;
  int z = 0;
  bool valid = false;
};

CesiumAsync::Future<std::optional<std::vector<std::byte>>>
tryGetReplacementImageAsync(
    const CesiumAsync::AsyncSystem& asyncSystem,
    const std::string& md5,
    const std::string& url,
    const TileXYZ& xyz) {

  if (!g_requestAsyncCallback || !xyz.valid) {
    return asyncSystem.createResolvedFuture<
        std::optional<std::vector<std::byte>>>(std::nullopt);
  }

  auto promise =
      asyncSystem.createPromise<std::optional<std::vector<std::byte>>>();
  auto future = promise.getFuture();
  auto* pContext = new AsyncReplacementContext{std::move(promise)};

  g_requestAsyncCallback(
      md5.c_str(),
      xyz.x,
      xyz.y,
      xyz.z,
      url.c_str(),
      pContext,
      onReplacementReady);

  return future;
}

std::string computeMd5Hex(std::span<const std::byte> data) {
  struct Md5State {
    uint32_t a = 0x67452301u;
    uint32_t b = 0xefcdab89u;
    uint32_t c = 0x98badcfeu;
    uint32_t d = 0x10325476u;
    uint64_t totalBits = 0;
    std::array<std::byte, 64> buffer{};
    size_t bufferSize = 0;
  } state;

  auto leftRotate = [](uint32_t x, uint32_t c) {
    return (x << c) | (x >> (32 - c));
  };

  auto processBlock = [&](const std::byte* block) {
    uint32_t M[16];
    for (int i = 0; i < 16; ++i) {
      const uint8_t* p = reinterpret_cast<const uint8_t*>(block + i * 4);
      M[i] = uint32_t(p[0]) | (uint32_t(p[1]) << 8) | (uint32_t(p[2]) << 16) |
             (uint32_t(p[3]) << 24);
    }

    uint32_t a = state.a;
    uint32_t b = state.b;
    uint32_t c = state.c;
    uint32_t d = state.d;

    auto F = [](uint32_t x, uint32_t y, uint32_t z) { return (x & y) | (~x & z); };
    auto G = [](uint32_t x, uint32_t y, uint32_t z) { return (x & z) | (y & ~z); };
    auto H = [](uint32_t x, uint32_t y, uint32_t z) { return x ^ y ^ z; };
    auto I = [](uint32_t x, uint32_t y, uint32_t z) { return y ^ (x | ~z); };

    auto step = [&](auto func, uint32_t& aRef, uint32_t bRef, uint32_t cRef,
                    uint32_t dRef, uint32_t m, uint32_t s, uint32_t t) {
      aRef = bRef + leftRotate(aRef + func(bRef, cRef, dRef) + m + t, s);
    };

    step(F, a, b, c, d, M[0], 7, 0xd76aa478u);
    step(F, d, a, b, c, M[1], 12, 0xe8c7b756u);
    step(F, c, d, a, b, M[2], 17, 0x242070dbu);
    step(F, b, c, d, a, M[3], 22, 0xc1bdceeeu);
    step(F, a, b, c, d, M[4], 7, 0xf57c0fafu);
    step(F, d, a, b, c, M[5], 12, 0x4787c62au);
    step(F, c, d, a, b, M[6], 17, 0xa8304613u);
    step(F, b, c, d, a, M[7], 22, 0xfd469501u);
    step(F, a, b, c, d, M[8], 7, 0x698098d8u);
    step(F, d, a, b, c, M[9], 12, 0x8b44f7afu);
    step(F, c, d, a, b, M[10], 17, 0xffff5bb1u);
    step(F, b, c, d, a, M[11], 22, 0x895cd7beu);
    step(F, a, b, c, d, M[12], 7, 0x6b901122u);
    step(F, d, a, b, c, M[13], 12, 0xfd987193u);
    step(F, c, d, a, b, M[14], 17, 0xa679438eu);
    step(F, b, c, d, a, M[15], 22, 0x49b40821u);

    step(G, a, b, c, d, M[1], 5, 0xf61e2562u);
    step(G, d, a, b, c, M[6], 9, 0xc040b340u);
    step(G, c, d, a, b, M[11], 14, 0x265e5a51u);
    step(G, b, c, d, a, M[0], 20, 0xe9b6c7aau);
    step(G, a, b, c, d, M[5], 5, 0xd62f105du);
    step(G, d, a, b, c, M[10], 9, 0x02441453u);
    step(G, c, d, a, b, M[15], 14, 0xd8a1e681u);
    step(G, b, c, d, a, M[4], 20, 0xe7d3fbc8u);
    step(G, a, b, c, d, M[9], 5, 0x21e1cde6u);
    step(G, d, a, b, c, M[14], 9, 0xc33707d6u);
    step(G, c, d, a, b, M[3], 14, 0xf4d50d87u);
    step(G, b, c, d, a, M[8], 20, 0x455a14edu);
    step(G, a, b, c, d, M[13], 5, 0xa9e3e905u);
    step(G, d, a, b, c, M[2], 9, 0xfcefa3f8u);
    step(G, c, d, a, b, M[7], 14, 0x676f02d9u);
    step(G, b, c, d, a, M[12], 20, 0x8d2a4c8au);

    step(H, a, b, c, d, M[5], 4, 0xfffa3942u);
    step(H, d, a, b, c, M[8], 11, 0x8771f681u);
    step(H, c, d, a, b, M[11], 16, 0x6d9d6122u);
    step(H, b, c, d, a, M[14], 23, 0xfde5380cu);
    step(H, a, b, c, d, M[1], 4, 0xa4beea44u);
    step(H, d, a, b, c, M[4], 11, 0x4bdecfa9u);
    step(H, c, d, a, b, M[7], 16, 0xf6bb4b60u);
    step(H, b, c, d, a, M[10], 23, 0xbebfbc70u);
    step(H, a, b, c, d, M[13], 4, 0x289b7ec6u);
    step(H, d, a, b, c, M[0], 11, 0xeaa127fau);
    step(H, c, d, a, b, M[3], 16, 0xd4ef3085u);
    step(H, b, c, d, a, M[6], 23, 0x04881d05u);
    step(H, a, b, c, d, M[9], 4, 0xd9d4d039u);
    step(H, d, a, b, c, M[12], 11, 0xe6db99e5u);
    step(H, c, d, a, b, M[15], 16, 0x1fa27cf8u);
    step(H, b, c, d, a, M[2], 23, 0xc4ac5665u);

    step(I, a, b, c, d, M[0], 6, 0xf4292244u);
    step(I, d, a, b, c, M[7], 10, 0x432aff97u);
    step(I, c, d, a, b, M[14], 15, 0xab9423a7u);
    step(I, b, c, d, a, M[5], 21, 0xfc93a039u);
    step(I, a, b, c, d, M[12], 6, 0x655b59c3u);
    step(I, d, a, b, c, M[3], 10, 0x8f0ccc92u);
    step(I, c, d, a, b, M[10], 15, 0xffeff47du);
    step(I, b, c, d, a, M[1], 21, 0x85845dd1u);
    step(I, a, b, c, d, M[8], 6, 0x6fa87e4fu);
    step(I, d, a, b, c, M[15], 10, 0xfe2ce6e0u);
    step(I, c, d, a, b, M[6], 15, 0xa3014314u);
    step(I, b, c, d, a, M[13], 21, 0x4e0811a1u);
    step(I, a, b, c, d, M[4], 6, 0xf7537e82u);
    step(I, d, a, b, c, M[11], 10, 0xbd3af235u);
    step(I, c, d, a, b, M[2], 15, 0x2ad7d2bbu);
    step(I, b, c, d, a, M[9], 21, 0xeb86d391u);

    state.a += a;
    state.b += b;
    state.c += c;
    state.d += d;
  };

  auto update = [&](std::span<const std::byte> input) {
    state.totalBits += uint64_t(input.size()) * 8u;

    size_t offset = 0;
    if (state.bufferSize > 0) {
      size_t toCopy = std::min(input.size(), state.buffer.size() - state.bufferSize);
      std::memcpy(state.buffer.data() + state.bufferSize, input.data(), toCopy);
      state.bufferSize += toCopy;
      offset += toCopy;
      if (state.bufferSize == state.buffer.size()) {
        processBlock(state.buffer.data());
        state.bufferSize = 0;
      }
    }

    for (; offset + 64 <= input.size(); offset += 64) {
      processBlock(input.data() + offset);
    }

    size_t remaining = input.size() - offset;
    if (remaining > 0) {
      std::memcpy(state.buffer.data(), input.data() + offset, remaining);
      state.bufferSize = remaining;
    }
  };

  update(data);

  uint64_t originalBits = state.totalBits;

  std::array<std::byte, 64> padding{};
  padding[0] = std::byte{0x80};
  size_t paddingSize = (state.bufferSize < 56) ? (56 - state.bufferSize)
                                               : (120 - state.bufferSize);
  update(std::span<const std::byte>(padding.data(), paddingSize));

  std::array<std::byte, 8> lengthBytes{};
  uint64_t bits = originalBits;
  for (size_t i = 0; i < 8; ++i) {
    lengthBytes[i] = std::byte(bits & 0xFFu);
    bits >>= 8u;
  }
  update(std::span<const std::byte>(lengthBytes.data(), lengthBytes.size()));

  std::array<uint8_t, 16> digest{};
  auto write32 = [&](uint32_t value, size_t offset) {
    digest[offset + 0] = uint8_t(value & 0xFFu);
    digest[offset + 1] = uint8_t((value >> 8) & 0xFFu);
    digest[offset + 2] = uint8_t((value >> 16) & 0xFFu);
    digest[offset + 3] = uint8_t((value >> 24) & 0xFFu);
  };
  write32(state.a, 0);
  write32(state.b, 4);
  write32(state.c, 8);
  write32(state.d, 12);

  static const char* hex = "0123456789abcdef";
  std::string result(32, '\0');
  for (size_t i = 0; i < 16; ++i) {
    result[i * 2] = hex[(digest[i] >> 4) & 0x0Fu];
    result[i * 2 + 1] = hex[digest[i] & 0x0Fu];
  }
  return result;
}


std::optional<int> parseInt(const std::string& value) {
  if (value.empty()) {
    return std::nullopt;
  }
  char* endPtr = nullptr;
  long v = std::strtol(value.c_str(), &endPtr, 10);
  if (endPtr == value.c_str() || *endPtr != '\0') {
    return std::nullopt;
  }
  return static_cast<int>(v);
}

std::optional<std::string> getQueryParam(const std::string& url, const std::string& key) {
  size_t queryPos = url.find('?');
  if (queryPos == std::string::npos) {
    return std::nullopt;
  }
  size_t pos = queryPos + 1;
  while (pos < url.size()) {
    size_t amp = url.find('&', pos);
    size_t end = amp == std::string::npos ? url.size() : amp;
    size_t eq = url.find('=', pos);
    if (eq != std::string::npos && eq < end) {
      std::string k = url.substr(pos, eq - pos);
      if (k == key) {
        return url.substr(eq + 1, end - eq - 1);
      }
    }
    if (amp == std::string::npos) {
      break;
    }
    pos = amp + 1;
  }
  return std::nullopt;
}

TileXYZ tryParseTileXYZ(const std::string& url) {
  TileXYZ result;
  auto qx = getQueryParam(url, "x");
  auto qy = getQueryParam(url, "y");
  auto qz = getQueryParam(url, "z");

  if (!qx && !qy && !qz) {
    qx = getQueryParam(url, "tilecol");
    qy = getQueryParam(url, "tilerow");
    qz = getQueryParam(url, "tilematrix");
  }

  if (qx && qy && qz) {
    auto ix = parseInt(*qx);
    auto iy = parseInt(*qy);
    auto iz = parseInt(*qz);
    if (ix && iy && iz) {
      result.x = *ix;
      result.y = *iy;
      result.z = *iz;
      result.valid = true;
      return result;
    }
  }

  std::vector<std::string> parts;
  size_t start = 0;
  while (start < url.size()) {
    size_t slash = url.find('/', start);
    size_t end = slash == std::string::npos ? url.size() : slash;
    std::string part = url.substr(start, end - start);
    if (!part.empty()) {
      size_t query = part.find('?');
      if (query != std::string::npos) {
        part = part.substr(0, query);
      }
      size_t dot = part.find('.');
      if (dot != std::string::npos) {
        part = part.substr(0, dot);
      }
      parts.push_back(part);
    }
    if (slash == std::string::npos) {
      break;
    }
    start = slash + 1;
  }

  if (parts.size() >= 3) {
    const std::string& zStr = parts[parts.size() - 3];
    const std::string& xStr = parts[parts.size() - 2];
    const std::string& yStr = parts[parts.size() - 1];
    auto iz = parseInt(zStr);
    auto ix = parseInt(xStr);
    auto iy = parseInt(yStr);
    if (ix && iy && iz) {
      result.x = *ix;
      result.y = *iy;
      result.z = *iz;
      result.valid = true;
    }
  }

  return result;
}

std::mutex g_diskCacheMutex;
std::string g_diskCacheRoot;
const std::string g_diskCacheSourceId = "geovis";

std::filesystem::path buildDiskCachePath(
    const std::string& root,
    const std::string& sourceId,
    int x,
    int y,
    int z) {
  return std::filesystem::path(root) / sourceId / std::to_string(z) /
         std::to_string(x) / (std::to_string(y) + ".bo");
}

std::optional<std::vector<std::byte>> readDiskCacheInternal(
    const std::string& root,
    const std::string& sourceId,
    int x,
    int y,
    int z) {
  std::filesystem::path filePath =
      buildDiskCachePath(root, sourceId, x, y, z);
  std::error_code ec;
  if (!std::filesystem::exists(filePath, ec) || ec) {
    
    return std::nullopt;
  }

  std::ifstream input(filePath, std::ios::binary);
  if (!input) {
    return std::nullopt;
  }

  input.seekg(0, std::ios::end);
  std::streamsize size = input.tellg();
  if (size <= 0) {
    return std::nullopt;
  }

  input.seekg(0, std::ios::beg);
  std::vector<std::byte> buffer(static_cast<size_t>(size));
  if (!input.read(reinterpret_cast<char*>(buffer.data()), size)) {
    return std::nullopt;
  }

  return buffer;
}

void writeDiskCacheInternal(
    const std::string& root,
    const std::string& sourceId,
    int x,
    int y,
    int z,
    const std::span<const std::byte>& data) {
  if (data.empty()) {
    return;
  }

  std::filesystem::path filePath =
      buildDiskCachePath(root, sourceId, x, y, z);
  std::error_code ec;
  std::filesystem::create_directories(filePath.parent_path(), ec);
  if (ec) {
    return;
  }

  std::filesystem::path tmpPath = filePath;
  tmpPath += ".tmp";
  std::ofstream output(tmpPath, std::ios::binary | std::ios::trunc);
  if (!output) {
    return;
  }

  output.write(reinterpret_cast<const char*>(data.data()),
               static_cast<std::streamsize>(data.size()));
  output.close();
  if (!output) {
    std::filesystem::remove(tmpPath, ec);
    return;
  }

  std::filesystem::rename(tmpPath, filePath, ec);
  if (ec) {
    std::filesystem::remove(tmpPath, ec);
  }
}

} // namespace

void setDiskCacheRoot(const std::string& root) {
  std::lock_guard<std::mutex> lock(g_diskCacheMutex);
  g_diskCacheRoot = root;
}

std::string getDiskCacheRoot() {
  std::lock_guard<std::mutex> lock(g_diskCacheMutex);
  return g_diskCacheRoot;
}

std::optional<std::vector<std::byte>> readDiskCacheForTile(
    const std::string& sourceId,
    int x,
    int y,
    int z) {
  std::string root = getDiskCacheRoot();
  if (root.empty()) {
    return std::nullopt;
  }
  return readDiskCacheInternal(root, sourceId, x, y, z);
}

void writeDiskCacheForTile(
    const std::string& sourceId,
    int x,
    int y,
    int z,
    const std::span<const std::byte>& data) {
  std::string root = getDiskCacheRoot();
  if (root.empty()) {
    return;
  }
  writeDiskCacheInternal(root, sourceId, x, y, z, data);
}

void setTileMd5Callback(TileMd5CallbackC callback) {
  g_tileMd5Callback = callback;
}

RasterOverlayTileProvider::RasterOverlayTileProvider(
    const CesiumUtility::IntrusivePointer<const RasterOverlay>& pCreator,
    const CreateRasterOverlayTileProviderParameters& parameters,
    const CesiumGeospatial::Projection& projection,
    const CesiumGeometry::Rectangle& coverageRectangle) noexcept
    : _pOwner(const_intrusive_cast<RasterOverlay>(
          parameters.pOwner ? parameters.pOwner : pCreator)),
      _externals(parameters.externals),
      _credits(),
      _projection(projection),
      _coverageRectangle(coverageRectangle),
      _destructionCompleteDetails(),
      _pCreditSource(
          parameters.pCreditSource ? parameters.pCreditSource
                                   : std::make_shared<CreditSource>(
                                         parameters.externals.pCreditSystem)) {
  CESIUM_ASSERT(
      this->_pCreditSource->getCreditSystem() ==
      parameters.externals.pCreditSystem.get());
}

RasterOverlayTileProvider::~RasterOverlayTileProvider() noexcept {
  if (this->_destructionCompleteDetails) {
    this->_destructionCompleteDetails->promise.resolve();
  }
}

CesiumAsync::SharedFuture<void>&
RasterOverlayTileProvider::getAsyncDestructionCompleteEvent() {
  if (!this->_destructionCompleteDetails) {
    auto promise = this->_externals.asyncSystem.createPromise<void>();
    auto sharedFuture = promise.getFuture().share();
    this->_destructionCompleteDetails.emplace(DestructionCompleteDetails{
        std::move(promise),
        std::move(sharedFuture)});
  }

  return this->_destructionCompleteDetails->future;
}

RasterOverlay& RasterOverlayTileProvider::getOwner() noexcept {
  return *this->_pOwner;
}

const RasterOverlay& RasterOverlayTileProvider::getOwner() const noexcept {
  return *this->_pOwner;
}

const RasterOverlayExternals&
RasterOverlayTileProvider::getExternals() const noexcept {
  return this->_externals;
}

const std::shared_ptr<CesiumAsync::IAssetAccessor>&
RasterOverlayTileProvider::getAssetAccessor() const noexcept {
  return this->_externals.pAssetAccessor;
}

const std::shared_ptr<CesiumUtility::CreditSystem>&
RasterOverlayTileProvider::getCreditSystem() const noexcept {
  return this->_externals.pCreditSystem;
}

const CesiumAsync::AsyncSystem&
RasterOverlayTileProvider::getAsyncSystem() const noexcept {
  return this->_externals.asyncSystem;
}

const std::shared_ptr<IPrepareRasterOverlayRendererResources>&
RasterOverlayTileProvider::getPrepareRendererResources() const noexcept {
  return this->_externals.pPrepareRendererResources;
}

const std::shared_ptr<spdlog::logger>&
RasterOverlayTileProvider::getLogger() const noexcept {
  return this->_externals.pLogger;
}

const CesiumGeospatial::Projection&
RasterOverlayTileProvider::getProjection() const noexcept {
  return this->_projection;
}

const CesiumGeometry::Rectangle&
RasterOverlayTileProvider::getCoverageRectangle() const noexcept {
  return this->_coverageRectangle;
}

const CesiumUtility::CreditSource&
RasterOverlayTileProvider::getCreditSource() const noexcept {
  return *this->_pCreditSource;
}

std::vector<CesiumUtility::Credit>&
RasterOverlayTileProvider::getCredits() noexcept {
  return this->_credits;
}

const std::vector<CesiumUtility::Credit>&
RasterOverlayTileProvider::getCredits() const noexcept {
  return this->_credits;
}

void RasterOverlayTileProvider::addCredits(
    CreditReferencer& creditReferencer) noexcept {
  CESIUM_ASSERT(
      creditReferencer.getCreditSystem().get() ==
      this->_pCreditSource->getCreditSystem());
  for (const CesiumUtility::Credit& credit : this->_credits) {
    CESIUM_ASSERT(
        this->getCreditSystem()->getCreditSource(credit) ==
        this->_pCreditSource.get());
    creditReferencer.addCreditReference(credit);
  }
}

CesiumAsync::Future<LoadedRasterOverlayImage>
RasterOverlayTileProvider::loadTileImageFromUrl(
    const std::string& url,
    const std::vector<IAssetAccessor::THeader>& headers,
    LoadTileImageFromUrlOptions&& options) const {

  struct PreValidationResult {
    std::shared_ptr<IAssetRequest> pRequest;
    LoadTileImageFromUrlOptions options;
    std::string md5;
    TileXYZ xyz;
    bool isError;
    std::optional<LoadedRasterOverlayImage> errorResult;
  };

  auto asyncSystem = this->getAsyncSystem();
  auto Ktx2TranscodeTargets =
      this->getOwner().getOptions().ktx2TranscodeTargets;

  LoadTileImageFromUrlOptions optionsLocal = std::move(options);
  return this->getAssetAccessor()
      ->get(
          asyncSystem,
          url,
          headers,
          [callback = this->_requestCallback](
              std::shared_ptr<IAssetRequest> pRequest) {
            if (callback) {
              callback(std::move(pRequest));
            }
          })
      .thenInWorkerThread(
          [options = std::move(optionsLocal)](
              std::shared_ptr<IAssetRequest>&& pRequest) mutable {
                      CESIUM_TRACE("load image");
                      const IAssetResponse* pResponse = pRequest->response();
                      if (pResponse == nullptr) {
                        ErrorList errors;
                        errors.emplaceError(fmt::format(
                            "Image request for {} failed.",
                            pRequest->url()));
                        return PreValidationResult{
                            nullptr,
                            std::move(options),
                            "",
                            {},
                            true,
                            LoadedRasterOverlayImage{
                                nullptr,
                                options.rectangle,
                                std::move(options.credits),
                                std::move(errors),
                                options.moreDetailAvailable}};
                      }

                      if (pResponse->statusCode() != 0 &&
                          (pResponse->statusCode() < 200 ||
                           pResponse->statusCode() >= 300)) {
                        ErrorList errors;
                        errors.emplaceError(fmt::format(
                            "Received response code {} for image {}.",
                            pResponse->statusCode(),
                            pRequest->url()));
                        return PreValidationResult{
                            nullptr,
                            std::move(options),
                            "",
                            {},
                            true,
                            LoadedRasterOverlayImage{
                                nullptr,
                                options.rectangle,
                                std::move(options.credits),
                                std::move(errors),
                                options.moreDetailAvailable}};
                      }

                      if (pResponse->data().empty()) {
                        if (options.allowEmptyImages) {
                          return PreValidationResult{
                              nullptr,
                              std::move(options),
                              "",
                              {},
                              true,
                              LoadedRasterOverlayImage{
                                  new CesiumGltf::ImageAsset(),
                                  options.rectangle,
                                  std::move(options.credits),
                                  {},
                                  options.moreDetailAvailable}};
                        }

                        ErrorList errors;
                        errors.emplaceError(fmt::format(
                            "Image response for {} is empty.",
                            pRequest->url()));
                        return PreValidationResult{
                            nullptr,
                            std::move(options),
                            "",
                            {},
                            true,
                            LoadedRasterOverlayImage{
                                nullptr,
                                options.rectangle,
                                std::move(options.credits),
                                std::move(errors),
                                options.moreDetailAvailable}};
                      }

                      const std::span<const std::byte> data =
                          pResponse->data();
                      std::string md5 = computeMd5Hex(data);
                      TileXYZ xyz = tryParseTileXYZ(pRequest->url());

                      if (xyz.valid) {
                        writeDiskCacheForTile(
                            g_diskCacheSourceId,
                            xyz.x,
                            xyz.y,
                            xyz.z,
                            data);
                      }

                      return PreValidationResult{
                          std::move(pRequest),
                          std::move(options),
                          std::move(md5),
                          xyz,
                          false,
                          std::nullopt};
          })

      .thenInMainThread(
          [asyncSystem,
           Ktx2TranscodeTargets](PreValidationResult&& result) {
            if (result.isError) {
              return asyncSystem.createResolvedFuture(
                  std::move(*result.errorResult));
            }

            auto pRequest = result.pRequest;
            auto options = std::move(result.options);
            auto md5 = std::move(result.md5);
            auto xyz = result.xyz;

            return tryGetReplacementImageAsync(asyncSystem, md5, pRequest->url(), xyz)
                .thenInWorkerThread(
                    [pRequest,
                     options = std::move(options),
                     Ktx2TranscodeTargets](
                        std::optional<std::vector<std::byte>>&& replacement)
                        mutable {
                      const std::span<const std::byte> data =
                          pRequest->response()->data();
                      std::span<const std::byte> imageData = data;
                      if (replacement) {
                        imageData = std::span<const std::byte>(*replacement);
                      }

                      CesiumGltfReader::ImageReaderResult loadedImage =
                          ImageDecoder::readImage(
                              imageData,
                              Ktx2TranscodeTargets);

                      if (!loadedImage.errors.empty()) {
                        loadedImage.errors.push_back(
                            "Image url: " + pRequest->url());
                      }
                      if (!loadedImage.warnings.empty()) {
                        loadedImage.warnings.push_back(
                            "Image url: " + pRequest->url());
                      }

                      return LoadedRasterOverlayImage{
                          loadedImage.pImage,
                          options.rectangle,
                          std::move(options.credits),
                          ErrorList{
                              std::move(loadedImage.errors),
                              std::move(loadedImage.warnings)},
                          options.moreDetailAvailable};
                    });
          });
}

} // namespace CesiumRasterOverlays

extern "C" {

#if defined(_WIN32)
__declspec(dllexport)
#endif
void SetRequestTileReplacementAsyncCallback(
    CesiumRasterOverlays::RequestTileReplacementAsyncCallback callback) {
  spdlog::info(
      "SetRequestTileReplacementAsyncCallback called callback={}",
      reinterpret_cast<const void*>(callback));
  CesiumRasterOverlays::g_requestAsyncCallback = callback;
}

#if defined(_WIN32)
__declspec(dllexport)
#endif
void SetTileMd5Callback(
    CesiumRasterOverlays::TileMd5CallbackC callback) {
  spdlog::info("SetTileMd5Callback called callback={}", reinterpret_cast<const void*>(callback));
  CesiumRasterOverlays::setTileMd5Callback(callback);
}

#if defined(_WIN32)
__declspec(dllexport)
#endif
void SetRasterOverlayDiskCacheRoot(const char* root) {
  CesiumRasterOverlays::setDiskCacheRoot(root ? root : "");
}

} // extern "C"

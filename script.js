(function () {
  "use strict";

  function $(id) {
    return document.getElementById(id);
  }

  function on(el, evt, fn, opts) {
    if (el) {
      el.addEventListener(evt, fn, opts || false);
    }
  }

  function clamp(val, min, max) {
    return Math.max(min, Math.min(max, val));
  }

  function showToast(msg) {
    var t = $("toastEl");
    if (!t) return;
    t.textContent = msg;
    t.classList.add("show");
    clearTimeout(showToast._timer);
    showToast._timer = setTimeout(function () {
      t.classList.remove("show");
    }, 2400);
  }

  function drawRoundedRect(ctx, x, y, w, h, r) {
    var rad = Math.min(r, w / 2, h / 2);
    ctx.beginPath();
    ctx.moveTo(x + rad, y);
    ctx.arcTo(x + w, y, x + w, y + h, rad);
    ctx.arcTo(x + w, y + h, x, y + h, rad);
    ctx.arcTo(x, y + h, x, y, rad);
    ctx.arcTo(x, y, x + w, y, rad);
    ctx.closePath();
  }

  // Application State
  var state = {
    activeTab: "camera",
    N: 10,
    unit: "mm",
    msd: 1,
    lc: 0.1,
    msr: 0,
    cvd: 0,
    zeroError: 0,
    swapScales: false, // false: Main=Top (Blue), Vernier=Bottom (Amber)
    rotationDeg: 0,    // 0, 90, 180, 270
    fineRotDeg: 0,
    bandHeight: 34,
    contrast: 1.3,
    polarity: "auto",
    detectedPolarity: "Auto",
    // Normalized marker coords in [0..1] relative to rotated source canvas
    seamY: 0.50,
    v0X: 0.18,
    vnX: 0.82,
    // Calibration drag state
    dragging: null, // 'seam' | 'v0' | 'vn' | 'span'
    dragOffsetX: 0,
    dragOffsetY: 0,
    // Live Camera 4-Corner Perspective Quad (normalized [0..1] on cameraStage)
    // Order: 0=TL, 1=TR, 2=BR, 3=BL of the Vernier Scale plate
    camCorners: [
      { x: 0.18, y: 0.50 },
      { x: 0.82, y: 0.50 },
      { x: 0.82, y: 0.72 },
      { x: 0.18, y: 0.72 }
    ],
    camDraggingCorner: -1,
    tapCornerMode: false,
    tapCornerStep: 0,
    autoTrackCorners: true,
    vernierLength: null,
    vernierBreadth: null,
    perspectiveMetrics: {
      angles: [90, 90, 90, 90],
      maxAngleErr: 0,
      capturedRatio: 2.91,
      actualRatio: null,
      ratioErrPct: null,
      status: "ok",
      guidance: "Perpendicular Alignment OK — Ready to Capture & Warp Top-Down",
      arrow: "90° OK"
    },
    // Source image state
    rawImage: null,
    rotatedCanvas: null,
    hasSource: false,
    // CV Analysis results
    analysis: {
      cvd: 0,
      subpixelCvd: 0,
      confidence: 0,
      candidates: [],
      mainProfile: [],
      vernierProfile: [],
      mainPeaks: [],
      vernierPeaks: [],
      uV0: 0,
      uVN: 1,
      stripWidth: 0
    },
    // Camera state
    stream: null,
    videoTrack: null,
    torchOn: false,
    zoom: 1.0,
    hwZoomSupported: false,
    hudRaf: null,
    teleTimer: null,
    prevTrackGray: null
  };

  // Offscreen canvas for camera telemetry & corner tracking
  var TRACK_W = 240;
  var TRACK_H = 180;
  var teleCanvas = document.createElement("canvas");
  teleCanvas.width = TRACK_W;
  teleCanvas.height = TRACK_H;
  var teleCtx = teleCanvas.getContext("2d", { willReadFrequently: true });

  function getDefaultCamCorners() {
    if (!state.swapScales) {
      // Main on Top (Blue), Vernier on Bottom (Amber)
      return [
        { x: 0.18, y: 0.50 },
        { x: 0.82, y: 0.50 },
        { x: 0.82, y: 0.72 },
        { x: 0.18, y: 0.72 }
      ];
    } else {
      // Vernier on Top (Amber), Main on Bottom (Blue)
      return [
        { x: 0.18, y: 0.28 },
        { x: 0.82, y: 0.28 },
        { x: 0.82, y: 0.50 },
        { x: 0.18, y: 0.50 }
      ];
    }
  }

  // ---------------- PERSPECTIVE GEOMETRY & TILT DIRECTION ENGINE ----------------
  function evaluatePerspectiveGeometry() {
    var stage = $("cameraStage");
    var sw = stage ? Math.max(300, stage.clientWidth || 640) : 640;
    var sh = stage ? Math.max(220, stage.clientHeight || 480) : 480;

    var pts = state.camCorners.map(function (c) {
      return { x: c.x * sw, y: c.y * sh };
    });

    // Compute internal angle (degrees) at each of the 4 vertices
    var angles = [];
    var maxAngleErr = 0;
    for (var i = 0; i < 4; i++) {
      var prev = pts[(i + 3) % 4];
      var curr = pts[i];
      var next = pts[(i + 1) % 4];
      var ux = prev.x - curr.x;
      var uy = prev.y - curr.y;
      var vx = next.x - curr.x;
      var vy = next.y - curr.y;
      var magU = Math.hypot(ux, uy) || 1e-6;
      var magV = Math.hypot(vx, vy) || 1e-6;
      var cosA = clamp((ux * vx + uy * vy) / (magU * magV), -1, 1);
      var deg = (Math.acos(cosA) * 180) / Math.PI;
      angles.push(deg);
      var err = Math.abs(deg - 90);
      if (err > maxAngleErr) maxAngleErr = err;
    }

    // Edge lengths in pixels
    var wTop = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y);
    var wBot = Math.hypot(pts[2].x - pts[3].x, pts[2].y - pts[3].y);
    var hLeft = Math.hypot(pts[3].x - pts[0].x, pts[3].y - pts[0].y);
    var hRight = Math.hypot(pts[2].x - pts[1].x, pts[2].y - pts[1].y);

    var avgL = 0.5 * (wTop + wBot);
    var avgB = Math.max(1e-3, 0.5 * (hLeft + hRight));
    var capturedRatio = avgL / avgB;

    // Optional actual L:B ratio check
    var L = state.vernierLength;
    var B = state.vernierBreadth;
    var hasDims = typeof L === "number" && isFinite(L) && L > 0 && typeof B === "number" && isFinite(B) && B > 0;
    var actualRatio = hasDims ? L / B : null;
    var ratioErrPct = hasDims ? (Math.abs(capturedRatio - actualRatio) / actualRatio) * 100 : null;

    // Determine tilt direction suggestions from perspective foreshortening
    var horizAsym = (hLeft - hRight) / Math.max(1, 0.5 * (hLeft + hRight)); // >0 means left is closer -> tilt right
    var vertAsym = (wTop - wBot) / Math.max(1, 0.5 * (wTop + wBot));     // >0 means top is closer -> tilt down
    var topSlopeDeg = (Math.atan2(pts[1].y - pts[0].y, pts[1].x - pts[0].x) * 180) / Math.PI;

    var hints = [];
    var arrows = [];

    if (horizAsym > 0.08) {
      hints.push("Tilt Camera RIGHT");
      arrows.push("→");
    } else if (horizAsym < -0.08) {
      hints.push("Tilt Camera LEFT");
      arrows.push("←");
    }

    if (vertAsym > 0.08) {
      hints.push("Tilt Camera DOWN");
      arrows.push("↓");
    } else if (vertAsym < -0.08) {
      hints.push("Tilt Camera UP");
      arrows.push("↑");
    }

    if (hints.length === 0 && maxAngleErr > 6.5) {
      if (Math.abs(topSlopeDeg) > 5) {
        hints.push(topSlopeDeg > 0 ? "Rotate Camera CCW" : "Rotate Camera CW");
        arrows.push(topSlopeDeg > 0 ? "↺" : "↻");
      } else {
        hints.push("Square Up Camera Angle");
        arrows.push("⌖");
      }
    }

    if (hasDims && ratioErrPct > 15) {
      if (capturedRatio < actualRatio) {
        hints.push("Reduce Left/Right Tilt (L foreshortened)");
        if (arrows.length === 0) arrows.push("↔");
      } else {
        hints.push("Reduce Up/Down Tilt (B foreshortened)");
        if (arrows.length === 0) arrows.push("↕");
      }
    }

    var angleTolerance = 14.0; // Reasonable angle error fixed by top-down warp
    var ratioOk = !hasDims || ratioErrPct <= 22.0;
    var status = "ok";
    var guidance = "";
    var arrowBadge = "90° OK";

    if (maxAngleErr <= 5.0 && (!hasDims || ratioErrPct <= 10.0)) {
      status = "ok";
      guidance = "Perpendicular View Verified — Ready to Capture & Warp Top-Down";
      arrowBadge = "✓ 90°";
    } else if (maxAngleErr <= angleTolerance && ratioOk) {
      status = "warn";
      var dirStr = hints.length ? hints.join(" & ") + " — " : "";
      guidance = dirStr + "Within warp tolerance (" + maxAngleErr.toFixed(1) + "° err, auto-corrected on capture)";
      arrowBadge = (arrows.join("") || "↗") + " " + maxAngleErr.toFixed(0) + "°";
    } else {
      status = "bad";
      var strongHint = hints.length ? hints.join(" & ") : "Align Camera Perpendicular to Scale";
      guidance = strongHint + " (Corner err: " + maxAngleErr.toFixed(1) + "°)";
      arrowBadge = (arrows.join("") || "⚠") + " " + maxAngleErr.toFixed(0) + "°";
    }

    state.perspectiveMetrics = {
      angles: angles,
      maxAngleErr: maxAngleErr,
      capturedRatio: capturedRatio,
      actualRatio: actualRatio,
      ratioErrPct: ratioErrPct,
      status: status,
      guidance: guidance,
      arrow: arrowBadge
    };

    // Update UI Telemetry Cards & Banner
    var banner = $("tiltGuideBanner");
    if (banner) {
      banner.classList.remove("ok", "warn", "bad");
      banner.classList.add(status);
    }
    if ($("tiltGuideText")) $("tiltGuideText").textContent = guidance;
    if ($("tiltArrowBadge")) $("tiltArrowBadge").textContent = arrowBadge;

    if ($("teleAngleVal")) {
      $("teleAngleVal").textContent = "90° ±" + maxAngleErr.toFixed(1) + "°";
    }
    if ($("teleAngleStatus")) {
      if (status === "ok") {
        $("teleAngleStatus").textContent = "Perpendicular";
        $("teleAngleStatus").style.color = "#10b981";
      } else if (status === "warn") {
        $("teleAngleStatus").textContent = "Warpable Tilt";
        $("teleAngleStatus").style.color = "#fbbf24";
      } else {
        $("teleAngleStatus").textContent = "Excessive Skew";
        $("teleAngleStatus").style.color = "#f43f5e";
      }
    }

    if ($("teleRatioVal")) {
      $("teleRatioVal").textContent = capturedRatio.toFixed(2) + " : 1";
    }
    if ($("teleRatioStatus")) {
      if (!hasDims) {
        $("teleRatioStatus").textContent = "Optional (L/B blank)";
        $("teleRatioStatus").style.color = "#94a3b8";
        if ($("ratioCheckChip")) $("ratioCheckChip").textContent = "Ratio Check: Optional";
      } else {
        var rTxt = "Target " + actualRatio.toFixed(2) + ":1 (" + ratioErrPct.toFixed(0) + "% diff)";
        $("teleRatioStatus").textContent = rTxt;
        $("teleRatioStatus").style.color = ratioErrPct <= 15 ? "#10b981" : ratioErrPct <= 25 ? "#fbbf24" : "#f43f5e";
        if ($("ratioCheckChip")) {
          $("ratioCheckChip").textContent = "L:B = " + actualRatio.toFixed(2) + " (" + (ratioErrPct <= 22 ? "Match" : "Tilted") + ")";
        }
      }
    }
  }

  // ---------------- 2D PROJECTIVE HOMOGRAPHY SOLVER & TOP-DOWN WARP ----------------
  // Solves 8x8 linear system A * h = b using Gaussian elimination with partial pivoting
  function solveLinear8(A, b) {
    var n = 8;
    var M = [];
    for (var i = 0; i < n; i++) {
      M[i] = A[i].slice();
      M[i].push(b[i]);
    }
    for (var col = 0; col < n; col++) {
      var maxRow = col;
      var maxVal = Math.abs(M[col][col]);
      for (var row = col + 1; row < n; row++) {
        var v = Math.abs(M[row][col]);
        if (v > maxVal) {
          maxVal = v;
          maxRow = row;
        }
      }
      if (maxVal < 1e-10) return null;
      var tmp = M[col];
      M[col] = M[maxRow];
      M[maxRow] = tmp;

      var piv = M[col][col];
      for (var j = col; j <= n; j++) M[col][j] /= piv;

      for (var r = 0; r < n; r++) {
        if (r !== col) {
          var factor = M[r][col];
          for (var c = col; c <= n; c++) {
            M[r][c] -= factor * M[col][c];
          }
        }
      }
    }
    var x = new Float64Array(n);
    for (var k = 0; k < n; k++) x[k] = M[k][n];
    return x;
  }

  // Computes Homography H mapping destination (u, v) -> source (x, y)
  function computeHomographyDstToSrc(dstPts, srcPts) {
    var A = [];
    var b = [];
    for (var i = 0; i < 4; i++) {
      var u = dstPts[i].x;
      var v = dstPts[i].y;
      var x = srcPts[i].x;
      var y = srcPts[i].y;
      A.push([u, v, 1, 0, 0, 0, -u * x, -v * x]);
      b.push(x);
      A.push([0, 0, 0, u, v, 1, -u * y, -v * y]);
      b.push(y);
    }
    var h = solveLinear8(A, b);
    if (!h) return null;
    return [h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1.0];
  }

  function warpVideoFrameTopDown(videoEl) {
    var vw = videoEl.videoWidth || 1280;
    var vh = videoEl.videoHeight || 720;

    // Capture raw full-resolution video frame
    var rawCanvas = document.createElement("canvas");
    rawCanvas.width = vw;
    rawCanvas.height = vh;
    var rawCtx = rawCanvas.getContext("2d", { willReadFrequently: true });
    rawCtx.drawImage(videoEl, 0, 0, vw, vh);
    var srcImg = rawCtx.getImageData(0, 0, vw, vh);
    var srcData = srcImg.data;

    // Map HUD normalized corners [0..1] into raw video pixel coords accounting for object-fit: cover + zoom
    var stage = $("cameraStage");
    var sw = stage ? Math.max(1, stage.clientWidth) : vw;
    var sh = stage ? Math.max(1, stage.clientHeight) : vh;
    var coverScale = Math.max(sw / vw, sh / vh);
    var renW = vw * coverScale;
    var renH = vh * coverScale;
    var offX = (sw - renW) / 2;
    var offY = (sh - renH) / 2;
    var z = state.hwZoomSupported ? 1.0 : Math.max(1.0, state.zoom);

    var srcPts = state.camCorners.map(function (c) {
      // Undo CSS scale(z) around stage center
      var hudX = sw / 2 + (c.x * sw - sw / 2) / z;
      var hudY = sh / 2 + (c.y * sh - sh / 2) / z;
      var vx = (hudX - offX) / coverScale;
      var vy = (hudY - offY) / coverScale;
      return {
        x: clamp(vx, 0, vw - 1),
        y: clamp(vy, 0, vh - 1)
      };
    });

    // Estimate rectified Vernier plate pixel dimensions
    var wTop = Math.hypot(srcPts[1].x - srcPts[0].x, srcPts[1].y - srcPts[0].y);
    var wBot = Math.hypot(srcPts[2].x - srcPts[3].x, srcPts[2].y - srcPts[3].y);
    var hLeft = Math.hypot(srcPts[3].x - srcPts[0].x, srcPts[3].y - srcPts[0].y);
    var hRight = Math.hypot(srcPts[2].x - srcPts[1].x, srcPts[2].y - srcPts[1].y);

    var vernW = Math.round(clamp(Math.max(wTop, wBot), 420, 1100));
    var vernH;
    var L = state.vernierLength;
    var B = state.vernierBreadth;
    if (typeof L === "number" && isFinite(L) && L > 0 && typeof B === "number" && isFinite(B) && B > 0) {
      vernH = Math.round(clamp(vernW * (B / L), 60, 420));
    } else {
      vernH = Math.round(clamp(Math.max(hLeft, hRight), 70, 380));
    }

    // Add horizontal margin + generous vertical margin so both Main Scale & Vernier Scale appear in top-down view
    var padX = Math.round(vernW * 0.12);
    var padY = Math.round(Math.max(vernH * 1.15, 110));
    var outW = vernW + padX * 2;
    var outH = vernH + padY * 2;

    var dstPts = [
      { x: padX, y: padY },
      { x: padX + vernW, y: padY },
      { x: padX + vernW, y: padY + vernH },
      { x: padX, y: padY + vernH }
    ];

    var H = computeHomographyDstToSrc(dstPts, srcPts);
    if (!H) {
      return {
        canvas: rawCanvas,
        seamY: 0.50,
        v0X: 0.18,
        vnX: 0.82
      };
    }

    var outCanvas = document.createElement("canvas");
    outCanvas.width = outW;
    outCanvas.height = outH;
    var outCtx = outCanvas.getContext("2d");
    var outImg = outCtx.createImageData(outW, outH);
    var dstData = outImg.data;

    var h0 = H[0], h1 = H[1], h2 = H[2];
    var h3 = H[3], h4 = H[4], h5 = H[5];
    var h6 = H[6], h7 = H[7];

    for (var v = 0; v < outH; v++) {
      var rowBaseX = h1 * v + h2;
      var rowBaseY = h4 * v + h5;
      var rowBaseW = h7 * v + 1.0;
      var dstRowOffset = v * outW * 4;

      for (var u = 0; u < outW; u++) {
        var denom = h6 * u + rowBaseW;
        var sx = (h0 * u + rowBaseX) / denom;
        var sy = (h3 * u + rowBaseY) / denom;
        var dIdx = dstRowOffset + u * 4;

        if (sx >= 0 && sx < vw - 1 && sy >= 0 && sy < vh - 1) {
          var x0 = sx | 0;
          var y0 = sy | 0;
          var fx = sx - x0;
          var fy = sy - y0;
          var w00 = (1 - fx) * (1 - fy);
          var w10 = fx * (1 - fy);
          var w01 = (1 - fx) * fy;
          var w11 = fx * fy;

          var i00 = (y0 * vw + x0) * 4;
          var i10 = i00 + 4;
          var i01 = i00 + vw * 4;
          var i11 = i01 + 4;

          dstData[dIdx] = (w00 * srcData[i00] + w10 * srcData[i10] + w01 * srcData[i01] + w11 * srcData[i11]) | 0;
          dstData[dIdx + 1] = (w00 * srcData[i00 + 1] + w10 * srcData[i10 + 1] + w01 * srcData[i01 + 1] + w11 * srcData[i11 + 1]) | 0;
          dstData[dIdx + 2] = (w00 * srcData[i00 + 2] + w10 * srcData[i10 + 2] + w01 * srcData[i01 + 2] + w11 * srcData[i11 + 2]) | 0;
          dstData[dIdx + 3] = 255;
        } else {
          dstData[dIdx] = 10;
          dstData[dIdx + 1] = 15;
          dstData[dIdx + 2] = 28;
          dstData[dIdx + 3] = 255;
        }
      }
    }

    outCtx.putImageData(outImg, 0, 0);

    // Exact normalized seam and V0/VN positions in the top-down warped image
    var seamNorm = !state.swapScales ? padY / outH : (padY + vernH) / outH;
    return {
      canvas: outCanvas,
      seamY: clamp(seamNorm, 0.15, 0.85),
      v0X: clamp(padX / outW, 0.04, 0.45),
      vnX: clamp((padX + vernW) / outW, 0.55, 0.96)
    };
  }

  // ---------------- TAB SWITCHING ----------------
  function switchTab(tab) {
    state.activeTab = tab;
    var camBtn = $("tabCameraBtn");
    var upBtn = $("tabUploadBtn");
    var camPanel = $("cameraPanel");
    var upPanel = $("uploadPanel");

    if (tab === "camera") {
      camBtn.classList.add("active");
      camBtn.setAttribute("aria-selected", "true");
      upBtn.classList.remove("active");
      upBtn.setAttribute("aria-selected", "false");
      camPanel.style.display = "flex";
      upPanel.style.display = "none";
      drawCameraHud();
    } else {
      upBtn.classList.add("active");
      upBtn.setAttribute("aria-selected", "true");
      camBtn.classList.remove("active");
      camBtn.setAttribute("aria-selected", "false");
      upPanel.style.display = "flex";
      camPanel.style.display = "none";
    }
  }

  on($("tabCameraBtn"), "click", function () { switchTab("camera"); });
  on($("tabUploadBtn"), "click", function () { switchTab("upload"); });
  on($("placeholderUploadBtn"), "click", function () { switchTab("upload"); });
  on($("switchUploadFromErrBtn"), "click", function () { switchTab("upload"); });

  // ---------------- SYNCED N & SWAP SCALES ----------------
  function setDivisionsN(newN, triggerAnalyze) {
    var nVal = Math.round(Number(newN));
    if (!isFinite(nVal) || nVal < 2) nVal = 2;
    if (nVal > 200) nVal = 200;
    state.N = nVal;

    if ($("calNInput")) $("calNInput").value = String(nVal);
    if ($("calcNInput")) $("calcNInput").value = String(nVal);
    if ($("cvdInput")) $("cvdInput").max = String(nVal);

    var rangeStr = "V0–V" + nVal;
    if ($("camVnRangeText")) $("camVnRangeText").textContent = rangeStr;
    if ($("calVnRangeText")) $("calVnRangeText").textContent = rangeStr;
    if ($("calHandleText")) $("calHandleText").textContent = "V" + nVal;

    if (state.cvd > nVal) {
      state.cvd = nVal;
      if ($("cvdInput")) $("cvdInput").value = String(nVal);
    }

    updateCalculator();
    drawCameraHud();
    if (triggerAnalyze !== false) {
      if (state.hasSource) {
        runCvAnalysis();
      } else {
        drawCalibrationCanvas();
        renderSignalGraph();
      }
    }
  }

  on($("calNMinusBtn"), "click", function () { setDivisionsN(state.N - 1, true); });
  on($("calNPlusBtn"), "click", function () { setDivisionsN(state.N + 1, true); });
  on($("calcNMinusBtn"), "click", function () { setDivisionsN(state.N - 1, true); });
  on($("calcNPlusBtn"), "click", function () { setDivisionsN(state.N + 1, true); });

  on($("calNInput"), "change", function (e) { setDivisionsN(e.target.value, true); });
  on($("calcNInput"), "change", function (e) { setDivisionsN(e.target.value, true); });

  function toggleSwapScales() {
    state.swapScales = !state.swapScales;
    var mainPos = state.swapScales ? "[Bottom]" : "[Top]";
    var vernPos = state.swapScales ? "[Top]" : "[Bottom]";

    if ($("camMainPosTag")) $("camMainPosTag").textContent = mainPos;
    if ($("camVernierPosTag")) $("camVernierPosTag").textContent = vernPos;
    if ($("calMainPosTag")) $("calMainPosTag").textContent = mainPos;
    if ($("calVernierPosTag")) $("calVernierPosTag").textContent = vernPos;

    state.camCorners = getDefaultCamCorners();
    evaluatePerspectiveGeometry();
    drawCameraHud();
    if (state.hasSource) {
      runCvAnalysis();
    } else {
      drawCalibrationCanvas();
    }
    showToast(state.swapScales ? "Swapped: Vernier on Top, Main on Bottom" : "Default: Main on Top, Vernier on Bottom");
  }

  on($("camSwapScalesBtn"), "click", toggleSwapScales);
  on($("calSwapScalesBtn"), "click", toggleSwapScales);

  // Optional Vernier Dimensions (L & B) Inputs
  on($("vernierLengthInput"), "input", function (e) {
    var v = parseFloat(e.target.value);
    state.vernierLength = isFinite(v) && v > 0 ? v : null;
    evaluatePerspectiveGeometry();
  });

  on($("vernierBreadthInput"), "input", function (e) {
    var v = parseFloat(e.target.value);
    state.vernierBreadth = isFinite(v) && v > 0 ? v : null;
    evaluatePerspectiveGeometry();
  });

  on($("clearDimsBtn"), "click", function () {
    state.vernierLength = null;
    state.vernierBreadth = null;
    if ($("vernierLengthInput")) $("vernierLengthInput").value = "";
    if ($("vernierBreadthInput")) $("vernierBreadthInput").value = "";
    evaluatePerspectiveGeometry();
    showToast("Cleared optional L & B ratio check");
  });

  // ---------------- IMAGE LOADING & 90° ROTATION ----------------
  function rebuildRotatedCanvas() {
    if (!state.rawImage) return;
    var srcW = state.rawImage.naturalWidth || state.rawImage.width;
    var srcH = state.rawImage.naturalHeight || state.rawImage.height;
    if (!srcW || !srcH) return;

    var angle = ((state.rotationDeg % 360) + 360) % 360;
    var swapDim = angle === 90 || angle === 270;
    var dstW = swapDim ? srcH : srcW;
    var dstH = swapDim ? srcW : srcH;

    var c = document.createElement("canvas");
    c.width = dstW;
    c.height = dstH;
    var ctx = c.getContext("2d");
    ctx.save();
    ctx.translate(dstW / 2, dstH / 2);
    ctx.rotate((angle * Math.PI) / 180);
    ctx.drawImage(state.rawImage, -srcW / 2, -srcH / 2, srcW, srcH);
    ctx.restore();

    state.rotatedCanvas = c;
    state.hasSource = true;

    var angleTxt = angle + "°";
    if ($("uploadAngleBadge")) $("uploadAngleBadge").textContent = angleTxt;
    if ($("calAngleBadge")) $("calAngleBadge").textContent = angleTxt;
    if ($("imageDimChip")) $("imageDimChip").textContent = dstW + " × " + dstH + " px (" + angleTxt + ")";
  }

  function rotateSource(deltaDeg) {
    state.rotationDeg = (((state.rotationDeg + deltaDeg) % 360) + 360) % 360;
    var angleTxt = state.rotationDeg + "°";
    if ($("uploadAngleBadge")) $("uploadAngleBadge").textContent = angleTxt;
    if ($("calAngleBadge")) $("calAngleBadge").textContent = angleTxt;

    if (!state.rawImage) {
      showToast("Rotation set to " + angleTxt);
      return;
    }
    rebuildRotatedCanvas();
    runCvAnalysis();
    showToast("Rotated to " + angleTxt);
  }

  on($("uploadRotateCCWBtn"), "click", function () { rotateSource(-90); });
  on($("uploadRotateCWBtn"), "click", function () { rotateSource(90); });
  on($("calRotateCCWBtn"), "click", function () { rotateSource(-90); });
  on($("calRotateCWBtn"), "click", function () { rotateSource(90); });

  function loadNewImageSource(imgOrCanvas, labelName) {
    state.rawImage = imgOrCanvas;
    state.rotationDeg = 0;
    state.fineRotDeg = 0;
    if ($("fineRotSlider")) $("fineRotSlider").value = "0";
    if ($("fineRotVal")) $("fineRotVal").textContent = "0.0°";
    if ($("uploadFileChip") && labelName) $("uploadFileChip").textContent = labelName;

    rebuildRotatedCanvas();
    runCvAnalysis();
  }

  function handleUploadedFile(file) {
    if (!file) return;
    var fileName = file.name || "Uploaded Image";

    function onImgReady(img) {
      state.seamY = 0.50;
      state.v0X = 0.18;
      state.vnX = 0.82;
      loadNewImageSource(img, fileName);
      showToast("Loaded image — drag Seam & V0/V" + state.N + " handles to align");
      var calSec = $("calibrationSection");
      if (calSec && typeof calSec.scrollIntoView === "function") {
        calSec.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    }

    try {
      var reader = new FileReader();
      reader.onload = function (ev) {
        var img = new Image();
        img.onload = function () { onImgReady(img); };
        img.onerror = function () { showToast("Could not decode selected image."); };
        img.src = ev.target.result;
      };
      reader.onerror = function () {
        var url = URL.createObjectURL(file);
        var img = new Image();
        img.onload = function () {
          onImgReady(img);
          URL.revokeObjectURL(url);
        };
        img.src = url;
      };
      reader.readAsDataURL(file);
    } catch (err) {
      var url = URL.createObjectURL(file);
      var img = new Image();
      img.onload = function () {
        onImgReady(img);
        URL.revokeObjectURL(url);
      };
      img.src = url;
    }
  }

  var fileInput = $("photoUploadInput");
  on(fileInput, "change", function (e) {
    var f = e.target.files && e.target.files[0];
    if (f) handleUploadedFile(f);
    e.target.value = "";
  });

  var dropzone = $("uploadDropzone");
  on(dropzone, "dragover", function (e) {
    e.preventDefault();
    dropzone.classList.add("dragover");
  });
  on(dropzone, "dragleave", function () {
    dropzone.classList.remove("dragover");
  });
  on(dropzone, "drop", function (e) {
    e.preventDefault();
    dropzone.classList.remove("dragover");
    var f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    if (f) handleUploadedFile(f);
  });

  // ---------------- LIVE CAMERA PIPELINE & CORNER TRACKING ----------------
  function setCameraButtons(isLive) {
    if ($("startCameraBtn")) $("startCameraBtn").disabled = isLive;
    if ($("captureFrameBtn")) $("captureFrameBtn").disabled = !isLive;
    if ($("restartCameraBtn")) $("restartCameraBtn").disabled = !isLive;
    if ($("stopCameraBtn")) $("stopCameraBtn").disabled = !isLive;
    if ($("cameraPlaceholder")) $("cameraPlaceholder").style.display = isLive ? "none" : "flex";
    if ($("camStatusChip")) $("camStatusChip").textContent = isLive ? "Live Feed Active" : "Camera Idle";
  }

  function stopCamera() {
    if (state.hudRaf) {
      cancelAnimationFrame(state.hudRaf);
      state.hudRaf = null;
    }
    if (state.teleTimer) {
      clearInterval(state.teleTimer);
      state.teleTimer = null;
    }
    if (state.stream) {
      try {
        state.stream.getTracks().forEach(function (t) { t.stop(); });
      } catch (e) {}
      state.stream = null;
    }
    state.videoTrack = null;
    state.torchOn = false;
    state.hwZoomSupported = false;
    state.prevTrackGray = null;
    if ($("torchBtn")) {
      $("torchBtn").disabled = true;
      $("torchBtn").textContent = "Torch: Off";
    }
    var video = $("cameraVideo");
    if (video) {
      video.srcObject = null;
      video.style.transform = "scale(1)";
    }
    setCameraButtons(false);
    drawCameraHud();
  }

  async function startCamera() {
    var errBanner = $("camErrorBanner");
    if (errBanner) errBanner.classList.remove("visible");

    if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
      if ($("camErrorText")) $("camErrorText").textContent = "Camera API not supported in this browser/context. Use Upload Photo.";
      if (errBanner) errBanner.classList.add("visible");
      return;
    }

    stopCamera();
    if ($("camStatusChip")) $("camStatusChip").textContent = "Starting...";

    var stream = null;
    var attempts = [
      {
        video: {
          facingMode: { ideal: "environment" },
          width: { ideal: 1920 },
          height: { ideal: 1080 }
        },
        audio: false
      },
      {
        video: { facingMode: "environment" },
        audio: false
      },
      {
        video: true,
        audio: false
      }
    ];

    var lastErr = null;
    for (var i = 0; i < attempts.length; i++) {
      try {
        stream = await navigator.mediaDevices.getUserMedia(attempts[i]);
        if (stream) break;
      } catch (err) {
        lastErr = err;
      }
    }

    if (!stream) {
      var reason = lastErr && lastErr.name ? lastErr.name : "Permission/Hardware Error";
      if ($("camErrorText")) {
        $("camErrorText").textContent = "Unable to start camera (" + reason + "). Allow camera permissions or upload a photo.";
      }
      if (errBanner) errBanner.classList.add("visible");
      setCameraButtons(false);
      return;
    }

    state.stream = stream;
    var video = $("cameraVideo");
    video.srcObject = stream;
    try {
      await video.play();
    } catch (e) {}

    var tracks = stream.getVideoTracks();
    state.videoTrack = tracks && tracks[0] ? tracks[0] : null;

    if (state.videoTrack && typeof state.videoTrack.getCapabilities === "function") {
      try {
        var caps = state.videoTrack.getCapabilities();
        if (caps && caps.torch) {
          $("torchBtn").disabled = false;
        }
        if (caps && caps.zoom) {
          state.hwZoomSupported = true;
          var zSlider = $("cameraZoomSlider");
          zSlider.min = String(caps.zoom.min || 1);
          zSlider.max = String(Math.min(caps.zoom.max || 4, 6));
          zSlider.step = String(caps.zoom.step || 0.1);
          zSlider.value = String(caps.zoom.min || 1);
          state.zoom = Number(zSlider.value);
          $("zoomValLabel").textContent = state.zoom.toFixed(1) + "x";
        }
      } catch (e) {}
    }

    setCameraButtons(true);
    startCameraTelemetryLoop();
    startHudRenderLoop();
  }

  function startHudRenderLoop() {
    function loop() {
      drawCameraHud();
      if (state.stream) {
        state.hudRaf = requestAnimationFrame(loop);
      }
    }
    state.hudRaf = requestAnimationFrame(loop);
  }

  // Lightweight Lucas-Kanade / SAD patch tracker to help corners follow slight hand movement
  function trackCornersInFrame(currGray) {
    if (!state.prevTrackGray || !state.autoTrackCorners || state.camDraggingCorner !== -1 || state.tapCornerMode) {
      state.prevTrackGray = currGray;
      return;
    }
    var prevGray = state.prevTrackGray;
    var patchR = 6;
    var searchR = 7;

    for (var cIdx = 0; cIdx < 4; cIdx++) {
      var cx = Math.round(state.camCorners[cIdx].x * TRACK_W);
      var cy = Math.round(state.camCorners[cIdx].y * TRACK_H);
      if (cx < patchR + searchR + 2 || cx >= TRACK_W - patchR - searchR - 2 ||
          cy < patchR + searchR + 2 || cy >= TRACK_H - patchR - searchR - 2) {
        continue;
      }

      var bestSad = Infinity;
      var zeroSad = 0;
      var bestDx = 0;
      var bestDy = 0;

      for (var dy = -searchR; dy <= searchR; dy++) {
        for (var dx = -searchR; dx <= searchR; dx++) {
          var sad = 0;
          for (var py = -patchR; py <= patchR; py++) {
            var rPrev = (cy + py) * TRACK_W;
            var rCurr = (cy + py + dy) * TRACK_W;
            for (var px = -patchR; px <= patchR; px++) {
              sad += Math.abs(prevGray[rPrev + cx + px] - currGray[rCurr + cx + px + dx]);
            }
          }
          if (dx === 0 && dy === 0) zeroSad = sad;
          if (sad < bestSad) {
            bestSad = sad;
            bestDx = dx;
            bestDy = dy;
          }
        }
      }

      // Update corner only when displacement improves match meaningfully
      if ((bestDx !== 0 || bestDy !== 0) && bestSad < zeroSad * 0.86) {
        state.camCorners[cIdx].x = clamp((cx + bestDx) / TRACK_W, 0.03, 0.97);
        state.camCorners[cIdx].y = clamp((cy + bestDy) / TRACK_H, 0.03, 0.97);
      }
    }

    state.prevTrackGray = currGray;
    evaluatePerspectiveGeometry();
  }

  function startCameraTelemetryLoop() {
    var video = $("cameraVideo");
    state.teleTimer = setInterval(function () {
      if (!video || video.readyState < 2) return;
      try {
        teleCtx.drawImage(video, 0, 0, TRACK_W, TRACK_H);
        var fullData = teleCtx.getImageData(0, 0, TRACK_W, TRACK_H).data;
        var currGray = new Uint8Array(TRACK_W * TRACK_H);
        for (var idx = 0, p = 0; idx < fullData.length; idx += 4, p++) {
          currGray[p] = (0.299 * fullData[idx] + 0.587 * fullData[idx + 1] + 0.114 * fullData[idx + 2]) | 0;
        }

        // Track 4 marked corners across frames
        trackCornersInFrame(currGray);

        // Focus (Laplacian variance) & Glare inside the central region
        var rx0 = Math.round(TRACK_W * 0.15);
        var ry0 = Math.round(TRACK_H * 0.22);
        var rw = Math.round(TRACK_W * 0.70);
        var rh = Math.round(TRACK_H * 0.56);

        var overexposed = 0;
        var sumLum = 0;
        var lapSum = 0;
        var lapSqSum = 0;
        var lapCount = 0;

        for (var r = ry0; r < ry0 + rh; r++) {
          for (var c = rx0; c < rx0 + rw; c++) {
            var pos = r * TRACK_W + c;
            var yVal = currGray[pos];
            sumLum += yVal;
            if (yVal > 242) overexposed++;
            if (r > ry0 && r < ry0 + rh - 1 && c > rx0 && c < rx0 + rw - 1) {
              var lap = -4 * yVal + currGray[pos - 1] + currGray[pos + 1] + currGray[pos - TRACK_W] + currGray[pos + TRACK_W];
              lapSum += lap;
              lapSqSum += lap * lap;
              lapCount++;
            }
          }
        }

        var meanLap = lapSum / Math.max(1, lapCount);
        var varLap = Math.max(0, lapSqSum / Math.max(1, lapCount) - meanLap * meanLap);
        var focusScore = Math.round(varLap);
        var totalPx = Math.max(1, rw * rh);
        var glarePct = (overexposed / totalPx) * 100;
        var avgBrightness = sumLum / totalPx;

        $("teleFocusVal").textContent = String(focusScore);
        if (focusScore >= 135) {
          $("teleFocusStatus").textContent = "Sharp";
          $("teleFocusStatus").style.color = "#10b981";
        } else if (focusScore >= 60) {
          $("teleFocusStatus").textContent = "Acceptable";
          $("teleFocusStatus").style.color = "#fbbf24";
        } else {
          $("teleFocusStatus").textContent = "Blurry — Hold Steady";
          $("teleFocusStatus").style.color = "#f43f5e";
        }

        $("teleGlareVal").textContent = glarePct.toFixed(1) + "% glare";
        if (glarePct > 14) {
          $("teleGlareStatus").textContent = "Glare — Tilt Slightly";
          $("teleGlareStatus").style.color = "#f43f5e";
        } else if (avgBrightness < 45) {
          $("teleGlareStatus").textContent = "Low Light";
          $("teleGlareStatus").style.color = "#fbbf24";
        } else {
          $("teleGlareStatus").textContent = "Optimal Lighting";
          $("teleGlareStatus").style.color = "#10b981";
        }
      } catch (e) {}
    }, 280);
  }

  on($("startCameraBtn"), "click", startCamera);
  on($("startCameraHeroBtn"), "click", startCamera);
  on($("restartCameraBtn"), "click", startCamera);
  on($("stopCameraBtn"), "click", stopCamera);

  on($("torchBtn"), "click", async function () {
    if (!state.videoTrack) return;
    try {
      state.torchOn = !state.torchOn;
      await state.videoTrack.applyConstraints({ advanced: [{ torch: state.torchOn }] });
      $("torchBtn").textContent = state.torchOn ? "Torch: On" : "Torch: Off";
    } catch (e) {
      state.torchOn = false;
      $("torchBtn").textContent = "Torch: Off";
      showToast("Torch not supported on this lens");
    }
  });

  on($("cameraZoomSlider"), "input", async function (e) {
    var z = Number(e.target.value) || 1;
    state.zoom = z;
    $("zoomValLabel").textContent = z.toFixed(1) + "x";
    if (state.hwZoomSupported && state.videoTrack) {
      try {
        await state.videoTrack.applyConstraints({ advanced: [{ zoom: z }] });
        return;
      } catch (err) {}
    }
    var video = $("cameraVideo");
    if (video) {
      video.style.transform = "scale(" + z + ")";
    }
  });

  // Corner Marking / Tap-4-Corners / Reset Quad / Auto-Track Controls
  on($("tapCornersBtn"), "click", function () {
    state.tapCornerMode = !state.tapCornerMode;
    state.tapCornerStep = 0;
    var btn = $("tapCornersBtn");
    if (state.tapCornerMode) {
      btn.classList.add("active-toggle");
      btn.textContent = "Tap Corner 1/4 (TL)...";
      showToast("Tap 4 corners of Vernier plate: TL → TR → BR → BL");
    } else {
      btn.classList.remove("active-toggle");
      btn.textContent = "Tap 4 Corners";
    }
    drawCameraHud();
  });

  on($("autoTrackBtn"), "click", function () {
    state.autoTrackCorners = !state.autoTrackCorners;
    state.prevTrackGray = null;
    $("autoTrackBtn").textContent = state.autoTrackCorners ? "Auto-Track: On" : "Auto-Track: Off";
    showToast(state.autoTrackCorners ? "Corner auto-tracking enabled" : "Corner auto-tracking paused");
  });

  on($("resetQuadBtn"), "click", function () {
    state.camCorners = getDefaultCamCorners();
    state.tapCornerMode = false;
    state.tapCornerStep = 0;
    state.prevTrackGray = null;
    if ($("tapCornersBtn")) {
      $("tapCornersBtn").classList.remove("active-toggle");
      $("tapCornersBtn").textContent = "Tap 4 Corners";
    }
    evaluatePerspectiveGeometry();
    drawCameraHud();
    showToast("Reset Vernier 4-corner quad");
  });

  // Interactive Dragging & Tapping of 4 Corners on Camera HUD Canvas
  function getHudPoint(evt) {
    var canvas = $("cameraHudCanvas");
    var rect = canvas.getBoundingClientRect();
    var clientX = evt.touches && evt.touches[0] ? evt.touches[0].clientX : evt.clientX;
    var clientY = evt.touches && evt.touches[0] ? evt.touches[0].clientY : evt.clientY;
    return {
      x: clamp((clientX - rect.left) / Math.max(1, rect.width), 0.02, 0.98),
      y: clamp((clientY - rect.top) / Math.max(1, rect.height), 0.02, 0.98),
      px: clientX - rect.left,
      py: clientY - rect.top,
      w: Math.max(1, rect.width),
      h: Math.max(1, rect.height)
    };
  }

  function onHudPointerDown(evt) {
    var pt = getHudPoint(evt);

    if (state.tapCornerMode) {
      if (evt.cancelable) evt.preventDefault();
      var step = state.tapCornerStep;
      state.camCorners[step] = { x: pt.x, y: pt.y };
      state.tapCornerStep++;
      var names = ["TL", "TR", "BR", "BL"];
      if (state.tapCornerStep < 4) {
        $("tapCornersBtn").textContent = "Tap Corner " + (state.tapCornerStep + 1) + "/4 (" + names[state.tapCornerStep] + ")...";
      } else {
        state.tapCornerMode = false;
        state.tapCornerStep = 0;
        state.prevTrackGray = null;
        $("tapCornersBtn").classList.remove("active-toggle");
        $("tapCornersBtn").textContent = "Tap 4 Corners";
        showToast("All 4 Vernier corners marked");
      }
      evaluatePerspectiveGeometry();
      drawCameraHud();
      return;
    }

    // Find nearest corner handle within 34px
    var bestIdx = -1;
    var bestDist = 34;
    for (var i = 0; i < 4; i++) {
      var cx = state.camCorners[i].x * pt.w;
      var cy = state.camCorners[i].y * pt.h;
      var d = Math.hypot(pt.px - cx, pt.py - cy);
      if (d < bestDist) {
        bestDist = d;
        bestIdx = i;
      }
    }

    if (bestIdx !== -1) {
      state.camDraggingCorner = bestIdx;
      if (evt.cancelable) evt.preventDefault();
    }
  }

  function onHudPointerMove(evt) {
    if (state.camDraggingCorner === -1) return;
    if (evt.cancelable) evt.preventDefault();
    var pt = getHudPoint(evt);
    state.camCorners[state.camDraggingCorner] = { x: pt.x, y: pt.y };
    state.prevTrackGray = null;
    evaluatePerspectiveGeometry();
    drawCameraHud();
  }

  function onHudPointerUp() {
    if (state.camDraggingCorner !== -1) {
      state.camDraggingCorner = -1;
    }
  }

  var hudCanvas = $("cameraHudCanvas");
  on(hudCanvas, "mousedown", onHudPointerDown);
  on(window, "mousemove", onHudPointerMove);
  on(window, "mouseup", onHudPointerUp);

  on(hudCanvas, "touchstart", onHudPointerDown, { passive: false });
  on(window, "touchmove", onHudPointerMove, { passive: false });
  on(window, "touchend", onHudPointerUp);

  // Capture & Top-Down Homography Warp Button
  on($("captureFrameBtn"), "click", function () {
    var video = $("cameraVideo");
    if (!video || video.readyState < 2) {
      showToast("Camera frame not ready yet");
      return;
    }

    var warped = warpVideoFrameTopDown(video);
    state.seamY = warped.seamY;
    state.v0X = warped.v0X;
    state.vnX = warped.vnX;

    var errDeg = state.perspectiveMetrics.maxAngleErr.toFixed(1);
    loadNewImageSource(
      warped.canvas,
      "Top-Down Warped (" + warped.canvas.width + "×" + warped.canvas.height + ", " + errDeg + "° corrected)"
    );
    showToast("Captured & warped to perpendicular top-down view (" + errDeg + "° tilt corrected)");

    var calSec = $("calibrationSection");
    if (calSec && typeof calSec.scrollIntoView === "function") {
      calSec.scrollIntoView({ behavior: "smooth", block: "start" });
    }
  });

  // ---------------- CAMERA HUD DRAWING (4-CORNER QUAD + ADJACENT MAIN ZONE) ----------------
  function drawCameraHud() {
    var canvas = $("cameraHudCanvas");
    var stage = $("cameraStage");
    if (!canvas || !stage) return;

    var rect = stage.getBoundingClientRect();
    var w = Math.max(300, Math.round(rect.width || 640));
    var h = Math.max(220, Math.round(rect.height || 480));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }

    var ctx = canvas.getContext("2d");
    ctx.clearRect(0, 0, w, h);

    var pts = state.camCorners.map(function (c) {
      return { x: c.x * w, y: c.y * h };
    });

    // Compute adjacent Blue Main Scale quad projected directly above (or below) the Vernier quad
    var mainTop = !state.swapScales;
    var mainPts;
    if (mainTop) {
      // Extrude upward from top edge (pts[0]..pts[1]) using side vectors (pts[0]-pts[3], pts[1]-pts[2])
      mainPts = [
        { x: pts[0].x + (pts[0].x - pts[3].x) * 0.9, y: pts[0].y + (pts[0].y - pts[3].y) * 0.9 },
        { x: pts[1].x + (pts[1].x - pts[2].x) * 0.9, y: pts[1].y + (pts[1].y - pts[2].y) * 0.9 },
        { x: pts[1].x, y: pts[1].y },
        { x: pts[0].x, y: pts[0].y }
      ];
    } else {
      // Extrude downward from bottom edge (pts[3]..pts[2])
      mainPts = [
        { x: pts[3].x, y: pts[3].y },
        { x: pts[2].x, y: pts[2].y },
        { x: pts[2].x + (pts[2].x - pts[1].x) * 0.9, y: pts[2].y + (pts[2].y - pts[1].y) * 0.9 },
        { x: pts[3].x + (pts[3].x - pts[0].x) * 0.9, y: pts[3].y + (pts[3].y - pts[0].y) * 0.9 }
      ];
    }

    // 1. Blue Main Scale Quad
    ctx.beginPath();
    ctx.moveTo(mainPts[0].x, mainPts[0].y);
    ctx.lineTo(mainPts[1].x, mainPts[1].y);
    ctx.lineTo(mainPts[2].x, mainPts[2].y);
    ctx.lineTo(mainPts[3].x, mainPts[3].y);
    ctx.closePath();
    ctx.fillStyle = "rgba(56, 189, 248, 0.13)";
    ctx.fill();
    ctx.strokeStyle = "rgba(56, 189, 248, 0.85)";
    ctx.lineWidth = 1.8;
    ctx.stroke();

    // 2. Amber Vernier Scale 4-Corner Perspective Quad
    var status = state.perspectiveMetrics.status;
    var quadStroke = status === "bad" ? "#f43f5e" : "#f59e0b";
    ctx.beginPath();
    ctx.moveTo(pts[0].x, pts[0].y);
    ctx.lineTo(pts[1].x, pts[1].y);
    ctx.lineTo(pts[2].x, pts[2].y);
    ctx.lineTo(pts[3].x, pts[3].y);
    ctx.closePath();
    ctx.fillStyle = "rgba(245, 158, 11, 0.15)";
    ctx.fill();
    ctx.strokeStyle = quadStroke;
    ctx.lineWidth = 2.4;
    ctx.stroke();

    // 3. Emerald Dashed Seam Line along the shared Main/Vernier boundary
    var seamP0 = mainTop ? pts[0] : pts[3];
    var seamP1 = mainTop ? pts[1] : pts[2];
    ctx.save();
    ctx.setLineDash([7, 5]);
    ctx.strokeStyle = "#10b981";
    ctx.lineWidth = 2.4;
    ctx.beginPath();
    ctx.moveTo(seamP0.x, seamP0.y);
    ctx.lineTo(seamP1.x, seamP1.y);
    ctx.stroke();
    ctx.restore();

    // Center HUD zone pills
    function drawHudPill(text, cx, cy, bg, fg) {
      ctx.font = "700 10px -apple-system, BlinkMacSystemFont, sans-serif";
      var tw = ctx.measureText(text).width;
      var pw = tw + 14;
      var ph = 18;
      ctx.fillStyle = bg;
      drawRoundedRect(ctx, cx - pw / 2, cy - ph / 2, pw, ph, 9);
      ctx.fill();
      ctx.fillStyle = fg;
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(text, cx, cy + 0.5);
    }

    var mainCx = (mainPts[0].x + mainPts[1].x + mainPts[2].x + mainPts[3].x) / 4;
    var mainCy = (mainPts[0].y + mainPts[1].y + mainPts[2].y + mainPts[3].y) / 4;
    var vernCx = (pts[0].x + pts[1].x + pts[2].x + pts[3].x) / 4;
    var vernCy = (pts[0].y + pts[1].y + pts[2].y + pts[3].y) / 4;

    drawHudPill("BLUE: MAIN SCALE", mainCx, mainCy, "rgba(7, 13, 25, 0.82)", "#38bdf8");
    drawHudPill("AMBER: VERNIER (V0–V" + state.N + ")", vernCx, vernCy, "rgba(7, 13, 25, 0.82)", "#fbbf24");

    // 4. Draw 4 Draggable Corner Handles with Live Vertex Angles (target 90°)
    var cornerNames = ["TL", "TR", "BR", "BL"];
    var angles = state.perspectiveMetrics.angles || [90, 90, 90, 90];

    for (var i = 0; i < 4; i++) {
      var p = pts[i];
      var ang = angles[i];
      var err = Math.abs(ang - 90);
      var badgeCol = err <= 6 ? "#10b981" : err <= 14 ? "#f59e0b" : "#f43f5e";

      // Outer dark ring + colored handle dot
      ctx.fillStyle = "#070d19";
      ctx.beginPath();
      ctx.arc(p.x, p.y, 11, 0, Math.PI * 2);
      ctx.fill();

      ctx.fillStyle = badgeCol;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 7.5, 0, Math.PI * 2);
      ctx.fill();

      // Corner ID + live angle label
      var label = cornerNames[i] + " " + Math.round(ang) + "°";
      var offLabelX = i === 0 || i === 3 ? -26 : 26;
      var offLabelY = i === 0 || i === 1 ? -16 : 16;
      drawHudPill(
        label,
        clamp(p.x + offLabelX, 34, w - 34),
        clamp(p.y + offLabelY, 14, h - 14),
        "rgba(7, 13, 25, 0.88)",
        badgeCol
      );
    }
  }

  // ---------------- CALIBRATION CANVAS (CLEAN OVERLAY + V0/VN HANDLES) ----------------
  function getCalibGeometry() {
    var canvas = $("calibCanvas");
    var w = canvas.width;
    var h = canvas.height;
    var v0X = clamp(state.v0X, 0.03, 0.92) * w;
    var vnX = clamp(state.vnX, 0.08, 0.97) * w;
    if (vnX - v0X < 40) {
      vnX = Math.min(w - 12, v0X + 40);
    }
    var seamY = clamp(state.seamY, 0.12, 0.88) * h;
    var scaleRatio = state.rotatedCanvas ? w / state.rotatedCanvas.width : 1;
    var bandH = Math.max(16, state.bandHeight * scaleRatio);
    var mainTop = !state.swapScales;
    var blueY = mainTop ? seamY - bandH - 2 : seamY + 2;
    var amberY = mainTop ? seamY + 2 : seamY - bandH - 2;
    var handleY = mainTop ? amberY + bandH : amberY;

    return {
      w: w,
      h: h,
      v0X: v0X,
      vnX: vnX,
      seamY: seamY,
      bandH: bandH,
      blueY: blueY,
      amberY: amberY,
      handleY: handleY
    };
  }

  function drawCalibrationCanvas() {
    var canvas = $("calibCanvas");
    var stage = $("calibStage");
    if (!canvas || !stage) return;

    var stageW = Math.max(300, Math.round(stage.clientWidth || 720));
    if (state.hasSource && state.rotatedCanvas) {
      var aspect = state.rotatedCanvas.height / state.rotatedCanvas.width;
      canvas.width = stageW;
      canvas.height = Math.max(220, Math.round(stageW * aspect));
    } else {
      canvas.width = stageW;
      canvas.height = Math.round(stageW * 0.56);
    }

    var ctx = canvas.getContext("2d");
    var w = canvas.width;
    var h = canvas.height;
    ctx.clearRect(0, 0, w, h);

    if (!state.hasSource || !state.rotatedCanvas) {
      ctx.fillStyle = "#080f1e";
      ctx.fillRect(0, 0, w, h);
      ctx.strokeStyle = "#1e293b";
      ctx.lineWidth = 1.5;
      ctx.strokeRect(12, 12, w - 24, h - 24);
      ctx.fillStyle = "#94a3b8";
      ctx.font = "600 14px -apple-system, BlinkMacSystemFont, sans-serif";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText("Capture & warp a scale photo or upload an image to begin", w / 2, h / 2);
      return;
    }

    // Draw source photo with fine rotation & contrast boost
    ctx.save();
    ctx.translate(w / 2, h / 2);
    ctx.rotate((state.fineRotDeg * Math.PI) / 180);
    ctx.drawImage(state.rotatedCanvas, -w / 2, -h / 2, w, h);
    ctx.restore();

    if (Math.abs(state.contrast - 1.0) > 0.04) {
      try {
        var imgData = ctx.getImageData(0, 0, w, h);
        var d = imgData.data;
        var cFactor = state.contrast;
        for (var i = 0; i < d.length; i += 4) {
          d[i] = clamp(128 + cFactor * (d[i] - 128), 0, 255);
          d[i + 1] = clamp(128 + cFactor * (d[i + 1] - 128), 0, 255);
          d[i + 2] = clamp(128 + cFactor * (d[i + 2] - 128), 0, 255);
        }
        ctx.putImageData(imgData, 0, 0);
      } catch (e) {}
    }

    var g = getCalibGeometry();
    var boxW = g.vnX - g.v0X;

    // 1. Low-opacity Blue Box (Main Scale) — clean, no floating text banner on image
    ctx.fillStyle = "rgba(56, 189, 248, 0.14)";
    ctx.fillRect(g.v0X, g.blueY, boxW, g.bandH);
    ctx.strokeStyle = "#38bdf8";
    ctx.lineWidth = 2;
    ctx.strokeRect(g.v0X, g.blueY, boxW, g.bandH);

    // 2. Low-opacity Amber Box (Vernier Scale) — clean, no floating text banner on image
    ctx.fillStyle = "rgba(245, 158, 11, 0.14)";
    ctx.fillRect(g.v0X, g.amberY, boxW, g.bandH);
    ctx.strokeStyle = "#f59e0b";
    ctx.lineWidth = 2;
    ctx.strokeRect(g.v0X, g.amberY, boxW, g.bandH);

    // 3. Subtle vertical dashed CVD indicator line across both bands
    var cvdFrac = clamp(state.cvd / Math.max(1, state.N), 0, 1);
    var cvdX = g.v0X + cvdFrac * boxW;
    var topBoxY = Math.min(g.blueY, g.amberY);
    var botBoxY = Math.max(g.blueY + g.bandH, g.amberY + g.bandH);
    ctx.save();
    ctx.setLineDash([4, 4]);
    ctx.strokeStyle = "rgba(16, 185, 129, 0.85)";
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    ctx.moveTo(cvdX, topBoxY - 4);
    ctx.lineTo(cvdX, botBoxY + 4);
    ctx.stroke();
    ctx.restore();

    // 4. Emerald Dashed Seam Line + central grip dot
    ctx.save();
    ctx.setLineDash([7, 5]);
    ctx.strokeStyle = "#10b981";
    ctx.lineWidth = 2.2;
    ctx.beginPath();
    ctx.moveTo(Math.max(8, g.v0X - 24), g.seamY);
    ctx.lineTo(Math.min(w - 8, g.vnX + 24), g.seamY);
    ctx.stroke();
    ctx.restore();

    var midX = (g.v0X + g.vnX) / 2;
    ctx.fillStyle = "#10b981";
    ctx.strokeStyle = "#070d19";
    ctx.lineWidth = 2;
    ctx.beginPath();
    ctx.arc(midX, g.seamY, 7, 0, Math.PI * 2);
    ctx.fill();
    ctx.stroke();

    // 5. V0–VN Slider Track & High-Contrast V0 / V{N} Pill Handles
    ctx.strokeStyle = "rgba(245, 158, 11, 0.9)";
    ctx.lineWidth = 2.5;
    ctx.beginPath();
    ctx.moveTo(g.v0X, g.handleY);
    ctx.lineTo(g.vnX, g.handleY);
    ctx.stroke();

    function drawEndpointHandle(hx, hy, label) {
      ctx.font = "800 11px ui-monospace, SFMono-Regular, Menlo, monospace";
      var tw = ctx.measureText(label).width;
      var pw = Math.max(28, tw + 12);
      var ph = 22;

      ctx.fillStyle = "#070d19";
      drawRoundedRect(ctx, hx - pw / 2 - 2, hy - ph / 2 - 2, pw + 4, ph + 4, 11);
      ctx.fill();

      ctx.fillStyle = "#f59e0b";
      drawRoundedRect(ctx, hx - pw / 2, hy - ph / 2, pw, ph, 9);
      ctx.fill();

      ctx.fillStyle = "#070d19";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(label, hx, hy + 0.5);
    }

    drawEndpointHandle(g.v0X, g.handleY, "V0");
    drawEndpointHandle(g.vnX, g.handleY, "V" + state.N);
  }

  // Pointer / Touch Dragging on Calibration Canvas
  function getCanvasPoint(evt) {
    var canvas = $("calibCanvas");
    var rect = canvas.getBoundingClientRect();
    var clientX = evt.touches && evt.touches[0] ? evt.touches[0].clientX : evt.clientX;
    var clientY = evt.touches && evt.touches[0] ? evt.touches[0].clientY : evt.clientY;
    var scaleX = canvas.width / Math.max(1, rect.width);
    var scaleY = canvas.height / Math.max(1, rect.height);
    return {
      x: (clientX - rect.left) * scaleX,
      y: (clientY - rect.top) * scaleY
    };
  }

  function onCalibPointerDown(evt) {
    if (!state.hasSource) return;
    var pt = getCanvasPoint(evt);
    var g = getCalibGeometry();
    var hitRadius = 28;

    var dV0 = Math.hypot(pt.x - g.v0X, pt.y - g.handleY);
    var dVN = Math.hypot(pt.x - g.vnX, pt.y - g.handleY);
    var dSeam = Math.abs(pt.y - g.seamY);

    if (dV0 <= hitRadius && dV0 <= dVN) {
      state.dragging = "v0";
      state.dragOffsetX = pt.x - g.v0X;
    } else if (dVN <= hitRadius) {
      state.dragging = "vn";
      state.dragOffsetX = pt.x - g.vnX;
    } else if (dSeam <= 22 && pt.x >= g.v0X - 30 && pt.x <= g.vnX + 30) {
      state.dragging = "seam";
      state.dragOffsetY = pt.y - g.seamY;
    } else if (Math.abs(pt.y - g.handleY) <= 18 && pt.x > g.v0X + 20 && pt.x < g.vnX - 20) {
      state.dragging = "span";
      state.dragOffsetX = pt.x - g.v0X;
    }

    if (state.dragging && evt.cancelable) {
      evt.preventDefault();
    }
  }

  function onCalibPointerMove(evt) {
    if (!state.dragging || !state.hasSource) return;
    if (evt.cancelable) evt.preventDefault();

    var pt = getCanvasPoint(evt);
    var canvas = $("calibCanvas");
    var w = canvas.width;
    var h = canvas.height;
    var minSpan = 36 / w;

    if (state.dragging === "v0") {
      var nx = (pt.x - state.dragOffsetX) / w;
      state.v0X = clamp(nx, 0.02, state.vnX - minSpan);
    } else if (state.dragging === "vn") {
      var nx2 = (pt.x - state.dragOffsetX) / w;
      state.vnX = clamp(nx2, state.v0X + minSpan, 0.98);
    } else if (state.dragging === "seam") {
      var ny = (pt.y - state.dragOffsetY) / h;
      state.seamY = clamp(ny, 0.10, 0.90);
    } else if (state.dragging === "span") {
      var span = state.vnX - state.v0X;
      var newV0 = clamp((pt.x - state.dragOffsetX) / w, 0.02, 0.98 - span);
      state.v0X = newV0;
      state.vnX = newV0 + span;
    }

    drawCalibrationCanvas();
  }

  function onCalibPointerUp() {
    if (state.dragging) {
      state.dragging = null;
      runCvAnalysis();
    }
  }

  var calCanvas = $("calibCanvas");
  on(calCanvas, "mousedown", onCalibPointerDown);
  on(window, "mousemove", onCalibPointerMove);
  on(window, "mouseup", onCalibPointerUp);

  on(calCanvas, "touchstart", onCalibPointerDown, { passive: false });
  on(window, "touchmove", onCalibPointerMove, { passive: false });
  on(window, "touchend", onCalibPointerUp);

  // Sliders & Calibration Buttons
  on($("fineRotSlider"), "input", function (e) {
    state.fineRotDeg = Number(e.target.value) || 0;
    $("fineRotVal").textContent = state.fineRotDeg.toFixed(1) + "°";
    drawCalibrationCanvas();
  });
  on($("fineRotSlider"), "change", function () {
    if (state.hasSource) runCvAnalysis();
  });

  on($("bandHeightSlider"), "input", function (e) {
    state.bandHeight = Number(e.target.value) || 34;
    $("bandHeightVal").textContent = state.bandHeight + " px";
    drawCalibrationCanvas();
  });
  on($("bandHeightSlider"), "change", function () {
    if (state.hasSource) runCvAnalysis();
  });

  on($("contrastSlider"), "input", function (e) {
    state.contrast = Number(e.target.value) || 1.3;
    $("contrastVal").textContent = state.contrast.toFixed(1) + "x";
    drawCalibrationCanvas();
  });
  on($("contrastSlider"), "change", function () {
    if (state.hasSource) runCvAnalysis();
  });

  on($("polaritySelect"), "change", function (e) {
    state.polarity = e.target.value;
    if (state.hasSource) runCvAnalysis();
  });

  on($("resetMarkersBtn"), "click", function () {
    state.seamY = 0.50;
    state.v0X = 0.18;
    state.vnX = 0.82;
    state.fineRotDeg = 0;
    if ($("fineRotSlider")) $("fineRotSlider").value = "0";
    if ($("fineRotVal")) $("fineRotVal").textContent = "0.0°";
    if (state.hasSource) {
      runCvAnalysis();
    } else {
      drawCalibrationCanvas();
    }
    showToast("Alignment markers reset");
  });

  on($("reanalyzeBtn"), "click", function () {
    if (!state.hasSource) {
      showToast("Capture or upload a scale photo first");
      return;
    }
    runCvAnalysis();
    showToast("CVD re-analyzed");
  });

  // ---------------- PURE-JS COMPUTER VISION CVD ENGINE ----------------
  function runCvAnalysis() {
    if (!state.hasSource || !state.rotatedCanvas) {
      drawCalibrationCanvas();
      renderLoupe();
      renderSignalGraph();
      return;
    }

    var src = state.rotatedCanvas;
    var sw = src.width;
    var sh = src.height;
    var sctx = src.getContext("2d", { willReadFrequently: true });
    var imgData = sctx.getImageData(0, 0, sw, sh).data;

    var v0Px = state.v0X * sw;
    var vnPx = state.vnX * sw;
    var spanPx = Math.max(20, vnPx - v0Px);
    var padPx = Math.max(8, Math.round(spanPx * 0.08));
    var startU = v0Px - padPx;
    var endU = vnPx + padPx;
    var stripW = Math.max(30, Math.round(endU - startU));

    var cx = sw / 2;
    var cy = sh / 2;
    var seamPy = state.seamY * sh;
    var theta = (state.fineRotDeg * Math.PI) / 180;
    var cosT = Math.cos(theta);
    var sinT = Math.sin(theta);

    var bandH = Math.max(8, Math.round(state.bandHeight));
    var seamGap = 3;
    var cFactor = state.contrast;

    function sampleLum(px, py) {
      var x = clamp(px, 0, sw - 1.001);
      var y = clamp(py, 0, sh - 1.001);
      var x0 = Math.floor(x);
      var y0 = Math.floor(y);
      var fx = x - x0;
      var fy = y - y0;

      var i00 = (y0 * sw + x0) * 4;
      var i10 = (y0 * sw + (x0 + 1)) * 4;
      var i01 = ((y0 + 1) * sw + x0) * 4;
      var i11 = ((y0 + 1) * sw + (x0 + 1)) * 4;

      var l00 = 0.299 * imgData[i00] + 0.587 * imgData[i00 + 1] + 0.114 * imgData[i00 + 2];
      var l10 = 0.299 * imgData[i10] + 0.587 * imgData[i10 + 1] + 0.114 * imgData[i10 + 2];
      var l01 = 0.299 * imgData[i01] + 0.587 * imgData[i01 + 1] + 0.114 * imgData[i01 + 2];
      var l11 = 0.299 * imgData[i11] + 0.587 * imgData[i11 + 1] + 0.114 * imgData[i11 + 2];

      var val = (1 - fy) * ((1 - fx) * l00 + fx * l10) + fy * ((1 - fx) * l01 + fx * l11);
      return clamp(128 + cFactor * (val - 128), 0, 255);
    }

    var topRaw = new Float64Array(stripW);
    var botRaw = new Float64Array(stripW);

    for (var u = 0; u < stripW; u++) {
      var ux = startU + u - cx;
      var uy = seamPy - cy;

      var sumTop = 0;
      var countTop = 0;
      for (var dyT = -(seamGap + bandH); dyT <= -seamGap; dyT++) {
        var rxT = cx + ux * cosT - (uy + dyT) * sinT;
        var ryT = cy + ux * sinT + (uy + dyT) * cosT;
        sumTop += sampleLum(rxT, ryT);
        countTop++;
      }
      topRaw[u] = sumTop / Math.max(1, countTop);

      var sumBot = 0;
      var countBot = 0;
      for (var dyB = seamGap; dyB <= seamGap + bandH; dyB++) {
        var rxB = cx + ux * cosT - (uy + dyB) * sinT;
        var ryB = cy + ux * sinT + (uy + dyB) * cosT;
        sumBot += sampleLum(rxB, ryB);
        countBot++;
      }
      botRaw[u] = sumBot / Math.max(1, countBot);
    }

    var mainRaw = state.swapScales ? botRaw : topRaw;
    var vernRaw = state.swapScales ? topRaw : botRaw;

    var pitchPx = spanPx / Math.max(1, state.N);
    var bgRadius = Math.max(5, Math.round(pitchPx * 0.65));

    function highPass(arr) {
      var n = arr.length;
      var out = new Float64Array(n);
      for (var i = 0; i < n; i++) {
        var a = Math.max(0, i - bgRadius);
        var b = Math.min(n - 1, i + bgRadius);
        var sum = 0;
        for (var k = a; k <= b; k++) sum += arr[k];
        out[i] = arr[i] - sum / (b - a + 1);
      }
      return out;
    }

    var mainDiff = highPass(mainRaw);
    var vernDiff = highPass(vernRaw);

    var pol = state.polarity;
    if (pol === "auto") {
      var darkEnergy = 0;
      var lightEnergy = 0;
      for (var i = 0; i < stripW; i++) {
        if (mainDiff[i] < 0) darkEnergy += mainDiff[i] * mainDiff[i];
        else lightEnergy += mainDiff[i] * mainDiff[i];
        if (vernDiff[i] < 0) darkEnergy += vernDiff[i] * vernDiff[i];
        else lightEnergy += vernDiff[i] * vernDiff[i];
      }
      pol = darkEnergy >= lightEnergy ? "dark" : "light";
      state.detectedPolarity = pol === "dark" ? "Auto → Dark" : "Auto → Light";
    } else {
      state.detectedPolarity = pol === "dark" ? "Dark Ticks" : "Light Ticks";
    }
    if ($("detectedPolarityChip")) $("detectedPolarityChip").textContent = "Polarity: " + state.detectedPolarity;

    function rectifyAndSmooth(diffArr) {
      var n = diffArr.length;
      var rect = new Float64Array(n);
      for (var i = 0; i < n; i++) {
        var v = pol === "dark" ? -diffArr[i] : diffArr[i];
        rect[i] = v > 0 ? v : 0;
      }
      var sm = new Float64Array(n);
      var maxV = 1e-6;
      for (var j = 0; j < n; j++) {
        var prev = j > 0 ? rect[j - 1] : rect[j];
        var next = j < n - 1 ? rect[j + 1] : rect[j];
        sm[j] = 0.25 * prev + 0.5 * rect[j] + 0.25 * next;
        if (sm[j] > maxV) maxV = sm[j];
      }
      for (var k = 0; k < n; k++) {
        sm[k] /= maxV;
      }
      return sm;
    }

    var M = rectifyAndSmooth(mainDiff);
    var V = rectifyAndSmooth(vernDiff);

    function findSubpixelPeaks(sig) {
      var peaks = [];
      for (var i = 1; i < sig.length - 1; i++) {
        if (sig[i] > 0.18 && sig[i] >= sig[i - 1] && sig[i] >= sig[i + 1]) {
          var denom = sig[i - 1] - 2 * sig[i] + sig[i + 1];
          var delta = Math.abs(denom) > 1e-6 ? 0.5 * (sig[i - 1] - sig[i + 1]) / denom : 0;
          delta = clamp(delta, -0.5, 0.5);
          peaks.push({ pos: i + delta, val: sig[i] });
        }
      }
      return peaks;
    }

    var mainPeaks = findSubpixelPeaks(M);
    var vernPeaks = findSubpixelPeaks(V);

    var uV0 = v0Px - startU;
    var uVN = vnPx - startU;
    var N = state.N;
    var stepU = (uVN - uV0) / Math.max(1, N);
    var corrWin = Math.max(3, Math.round(stepU * 0.35));
    var sigma = Math.max(1.2, stepU * 0.24);

    var scores = [];
    for (var k = 0; k <= N; k++) {
      var uNom = uV0 + k * stepU;

      var uTick = uNom;
      var bestVDist = stepU * 0.35;
      for (var vp = 0; vp < vernPeaks.length; vp++) {
        var dV = Math.abs(vernPeaks[vp].pos - uNom);
        if (dV <= bestVDist) {
          bestVDist = dV;
          uTick = vernPeaks[vp].pos;
        }
      }

      var minMDist = Infinity;
      var matchedMainVal = 0;
      for (var mp = 0; mp < mainPeaks.length; mp++) {
        var dM = Math.abs(mainPeaks[mp].pos - uTick);
        if (dM < minMDist) {
          minMDist = dM;
          matchedMainVal = mainPeaks[mp].val;
        }
      }

      var peakProx = isFinite(minMDist) ? Math.exp(-0.5 * Math.pow(minMDist / sigma, 2)) : 0;

      var centerIdx = clamp(Math.round(uTick), 0, stripW - 1);
      var wStart = Math.max(0, centerIdx - corrWin);
      var wEnd = Math.min(stripW - 1, centerIdx + corrWin);
      var dot = 0, normM = 0, normV = 0;
      for (var idx = wStart; idx <= wEnd; idx++) {
        dot += M[idx] * V[idx];
        normM += M[idx] * M[idx];
        normV += V[idx] * V[idx];
      }
      var ncc = normM > 1e-6 && normV > 1e-6 ? dot / Math.sqrt(normM * normV) : 0;

      var vAmp = V[centerIdx];
      var mAmp = Math.max(M[centerIdx], matchedMainVal);
      var tickStrength = Math.sqrt(clamp(vAmp * mAmp, 0, 1));

      var rawScore = (0.52 * peakProx + 0.33 * ncc + 0.15 * tickStrength) * 100;
      scores.push({
        div: k,
        score: clamp(rawScore, 0, 100),
        uPos: uTick,
        offsetPx: isFinite(minMDist) ? minMDist : 0
      });
    }

    var sorted = scores.slice().sort(function (a, b) { return b.score - a.score; });
    var winner = sorted[0] || { div: 0, score: 50, uPos: uV0, offsetPx: 0 };
    var runnerUp = sorted[1] || { score: winner.score * 0.85 };

    var margin = Math.max(0, winner.score - runnerUp.score);
    var confPct = Math.round(clamp(55 + margin * 1.8 + winner.score * 0.22, 42, 99));

    state.analysis = {
      cvd: winner.div,
      subpixelCvd: winner.div,
      confidence: confPct,
      candidates: sorted.slice(0, 3),
      mainProfile: M,
      vernierProfile: V,
      mainPeaks: mainPeaks,
      vernierPeaks: vernPeaks,
      uV0: uV0,
      uVN: uVN,
      stripWidth: stripW
    };

    selectCandidateCvd(winner.div);
  }

  function selectCandidateCvd(divIdx) {
    var idx = clamp(Math.round(divIdx), 0, state.N);
    state.cvd = idx;
    if ($("cvdInput")) $("cvdInput").value = String(idx);
    if ($("detectedCvdDisplay")) $("detectedCvdDisplay").textContent = "V" + idx;
    if ($("loupeTargetChip")) $("loupeTargetChip").textContent = "V" + idx;

    var a = state.analysis;
    if ($("confidenceBadge")) {
      $("confidenceBadge").textContent = state.hasSource ? "Confidence: " + a.confidence + "%" : "Confidence: --";
    }
    if ($("subpixelDisplay")) {
      $("subpixelDisplay").textContent = state.hasSource
        ? "Division " + idx + " of " + state.N + " • Best optical line coincidence"
        : "Capture or upload a scale photo to detect CVD";
    }

    var row = $("candidatesRow");
    if (row) {
      row.innerHTML = "";
      var list = a.candidates && a.candidates.length ? a.candidates : [{ div: idx, score: 0 }];
      list.forEach(function (cand, rank) {
        var btn = document.createElement("button");
        btn.type = "button";
        btn.className = "cand-chip" + (cand.div === idx ? " active" : "");
        btn.textContent = "#" + (rank + 1) + ": V" + cand.div + (state.hasSource ? " (" + Math.round(cand.score) + "%)" : "");
        on(btn, "click", function () {
          selectCandidateCvd(cand.div);
        });
        row.appendChild(btn);
      });
    }

    updateCalculator();
    drawCalibrationCanvas();
    renderLoupe();
    renderSignalGraph();
  }

  // ---------------- 4x VERIFICATION LOUPE ----------------
  function renderLoupe() {
    var canvas = $("loupeCanvas");
    if (!canvas) return;
    var ctx = canvas.getContext("2d");
    var w = canvas.width;
    var h = canvas.height;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = "#050914";
    ctx.fillRect(0, 0, w, h);

    if (!state.hasSource || !state.rotatedCanvas) {
      ctx.fillStyle = "#64748b";
      ctx.font = "600 12px -apple-system, BlinkMacSystemFont, sans-serif";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText("4× Loupe awaits image", w / 2, h / 2);
      return;
    }

    var src = state.rotatedCanvas;
    var sw = src.width;
    var sh = src.height;
    var frac = clamp(state.cvd / Math.max(1, state.N), 0, 1);
    var targetX = (state.v0X + frac * (state.vnX - state.v0X)) * sw;
    var targetY = state.seamY * sh;

    var zoomFactor = 4.0;
    var cropW = w / zoomFactor;
    var cropH = h / zoomFactor;

    ctx.save();
    ctx.translate(w / 2, h / 2);
    ctx.rotate((state.fineRotDeg * Math.PI) / 180);
    ctx.drawImage(
      src,
      targetX - cropW / 2,
      targetY - cropH / 2,
      cropW,
      cropH,
      -w / 2,
      -h / 2,
      w,
      h
    );
    ctx.restore();

    ctx.strokeStyle = "rgba(16, 185, 129, 0.85)";
    ctx.lineWidth = 1.5;
    ctx.beginPath();
    ctx.moveTo(w / 2, 0);
    ctx.lineTo(w / 2, h);
    ctx.stroke();

    ctx.save();
    ctx.setLineDash([4, 4]);
    ctx.strokeStyle = "rgba(248, 250, 252, 0.55)";
    ctx.beginPath();
    ctx.moveTo(0, h / 2);
    ctx.lineTo(w, h / 2);
    ctx.stroke();
    ctx.restore();

    var topLabel = state.swapScales ? "VERNIER SCALE (V" + state.cvd + ")" : "MAIN SCALE";
    var botLabel = state.swapScales ? "MAIN SCALE" : "VERNIER SCALE (V" + state.cvd + ")";
    var topColor = state.swapScales ? "#fbbf24" : "#38bdf8";
    var botColor = state.swapScales ? "#38bdf8" : "#fbbf24";

    ctx.font = "700 10px ui-monospace, monospace";
    ctx.textAlign = "left";
    ctx.fillStyle = "rgba(7, 13, 25, 0.8)";
    ctx.fillRect(6, 6, 145, 16);
    ctx.fillStyle = topColor;
    ctx.fillText(topLabel, 10, 14);

    ctx.fillStyle = "rgba(7, 13, 25, 0.8)";
    ctx.fillRect(6, h - 22, 145, 16);
    ctx.fillStyle = botColor;
    ctx.fillText(botLabel, 10, h - 14);
  }

  // ---------------- TOTAL READING CALCULATOR ----------------
  function updateCalculator() {
    var unit = ($("unitInput") && $("unitInput").value.trim()) || "mm";
    state.unit = unit;

    var suffixes = document.querySelectorAll(".unit-suffix");
    for (var i = 0; i < suffixes.length; i++) {
      suffixes[i].textContent = unit;
    }

    var pills = document.querySelectorAll(".unit-pill");
    for (var j = 0; j < pills.length; j++) {
      if (pills[j].getAttribute("data-unit") === unit) {
        pills[j].classList.add("active");
      } else {
        pills[j].classList.remove("active");
      }
    }

    var lc = Number($("lcInput") && $("lcInput").value);
    if (!isFinite(lc)) lc = 0;
    state.lc = lc;

    var msr = Number($("msrInput") && $("msrInput").value);
    if (!isFinite(msr)) msr = 0;
    state.msr = msr;

    var cvd = Number($("cvdInput") && $("cvdInput").value);
    if (!isFinite(cvd)) cvd = 0;
    state.cvd = cvd;

    var ze = Number($("zeroErrorInput") && $("zeroErrorInput").value);
    if (!isFinite(ze)) ze = 0;
    state.zeroError = ze;

    var total = msr + cvd * lc - ze;
    var decimals = lc > 0 && lc < 0.01 ? 4 : 3;
    var formattedTotal = total.toFixed(decimals) + " " + unit;

    if ($("lcSummaryChip")) $("lcSummaryChip").textContent = "LC = " + lc + " " + unit;
    if ($("totalFormulaText")) {
      $("totalFormulaText").textContent =
        "Total = " + msr + " + (" + cvd + " × " + lc + ") − (" + ze + ")";
    }
    if ($("totalReadingDisplay")) $("totalReadingDisplay").textContent = formattedTotal;
  }

  on($("unitInput"), "input", updateCalculator);
  var unitPillEls = document.querySelectorAll(".unit-pill");
  for (var up = 0; up < unitPillEls.length; up++) {
    on(unitPillEls[up], "click", function () {
      var u = this.getAttribute("data-unit");
      if ($("unitInput")) $("unitInput").value = u;
      updateCalculator();
    });
  }

  on($("autoCalcLcBtn"), "click", function () {
    var msd = Number($("msdInput") && $("msdInput").value);
    if (!isFinite(msd) || msd <= 0) msd = 1;
    state.msd = msd;
    var derivedLc = Number((msd / state.N).toFixed(6));
    if ($("lcInput")) $("lcInput").value = String(derivedLc);
    updateCalculator();
    showToast("LC = " + derivedLc + " " + state.unit + " (1 MSD / " + state.N + ")");
  });

  on($("lcInput"), "input", updateCalculator);
  on($("msrInput"), "input", updateCalculator);
  on($("zeroErrorInput"), "input", updateCalculator);
  on($("cvdInput"), "input", function (e) {
    var v = clamp(Math.round(Number(e.target.value) || 0), 0, state.N);
    state.cvd = v;
    if ($("detectedCvdDisplay")) $("detectedCvdDisplay").textContent = "V" + v;
    if ($("loupeTargetChip")) $("loupeTargetChip").textContent = "V" + v;
    updateCalculator();
    drawCalibrationCanvas();
    renderLoupe();
    renderSignalGraph();
  });

  on($("copyReadingBtn"), "click", function () {
    var text =
      "CVD: V" +
      state.cvd +
      " | MSR: " +
      state.msr +
      " " +
      state.unit +
      " | LC: " +
      state.lc +
      " " +
      state.unit +
      " | Total: " +
      ($("totalReadingDisplay") ? $("totalReadingDisplay").textContent : "");
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(function () {
        showToast("Copied reading to clipboard");
      }).catch(function () {
        showToast(text);
      });
    } else {
      showToast(text);
    }
  });

  // ---------------- 1D SIGNAL ALIGNMENT GRAPH ----------------
  function renderSignalGraph() {
    var canvas = $("signalCanvas");
    if (!canvas) return;
    var parentW = canvas.parentElement ? canvas.parentElement.clientWidth - 32 : 860;
    canvas.width = Math.max(300, Math.round(parentW));
    canvas.height = 220;

    var ctx = canvas.getContext("2d");
    var w = canvas.width;
    var h = canvas.height;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = "#050914";
    ctx.fillRect(0, 0, w, h);

    var padL = 24;
    var padR = 24;
    var padT = 22;
    var padB = 28;
    var plotW = w - padL - padR;
    var plotH = h - padT - padB;

    ctx.strokeStyle = "#1e293b";
    ctx.lineWidth = 1;
    for (var g = 0; g <= 4; g++) {
      var gy = padT + (plotH * g) / 4;
      ctx.beginPath();
      ctx.moveTo(padL, gy);
      ctx.lineTo(w - padR, gy);
      ctx.stroke();
    }

    var a = state.analysis;
    if (!state.hasSource || !a.mainProfile || a.mainProfile.length < 2) {
      ctx.fillStyle = "#64748b";
      ctx.font = "600 13px -apple-system, BlinkMacSystemFont, sans-serif";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText("1D Main vs. Vernier tick signal profiles will render after image capture/upload", w / 2, h / 2);
      return;
    }

    var M = a.mainProfile;
    var V = a.vernierProfile;
    var n = M.length;

    function uToX(u) {
      return padL + (u / Math.max(1, n - 1)) * plotW;
    }

    var stepU = (a.uVN - a.uV0) / Math.max(1, state.N);
    var cvdU = a.uV0 + state.cvd * stepU;
    var cvdX = uToX(cvdU);
    var bandHalfW = Math.max(8, (stepU / Math.max(1, n - 1)) * plotW * 0.42);

    ctx.fillStyle = "rgba(16, 185, 129, 0.18)";
    ctx.fillRect(cvdX - bandHalfW, padT, bandHalfW * 2, plotH);
    ctx.strokeStyle = "#10b981";
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    ctx.moveTo(cvdX, padT);
    ctx.lineTo(cvdX, padT + plotH);
    ctx.stroke();

    ctx.strokeStyle = "#38bdf8";
    ctx.lineWidth = 2;
    ctx.beginPath();
    for (var i = 0; i < n; i++) {
      var x = uToX(i);
      var y = padT + plotH * (1 - M[i]);
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.stroke();

    ctx.strokeStyle = "#f59e0b";
    ctx.lineWidth = 2;
    ctx.beginPath();
    for (var j = 0; j < n; j++) {
      var xv = uToX(j);
      var yv = padT + plotH * (1 - V[j]);
      if (j === 0) ctx.moveTo(xv, yv);
      else ctx.lineTo(xv, yv);
    }
    ctx.stroke();

    var labelStep = state.N > 25 ? 5 : state.N > 12 ? 2 : 1;
    ctx.font = "700 10px ui-monospace, monospace";
    ctx.textAlign = "center";
    ctx.textBaseline = "top";
    for (var k = 0; k <= state.N; k++) {
      var uk = a.uV0 + k * stepU;
      var xk = uToX(uk);
      ctx.strokeStyle = k === state.cvd ? "#10b981" : "#475569";
      ctx.lineWidth = k === state.cvd ? 2 : 1;
      ctx.beginPath();
      ctx.moveTo(xk, padT + plotH);
      ctx.lineTo(xk, padT + plotH + 5);
      ctx.stroke();

      if (k % labelStep === 0 || k === state.N || k === state.cvd) {
        ctx.fillStyle = k === state.cvd ? "#6ee7b7" : "#94a3b8";
        ctx.fillText(String(k), xk, padT + plotH + 7);
      }
    }
  }

  // Window Resize Handler
  on(window, "resize", function () {
    evaluatePerspectiveGeometry();
    drawCameraHud();
    drawCalibrationCanvas();
    renderSignalGraph();
  });

  // Initial Boot
  setDivisionsN(10, false);
  updateCalculator();
  evaluatePerspectiveGeometry();
  drawCameraHud();
  drawCalibrationCanvas();
  renderLoupe();
  renderSignalGraph();
})();

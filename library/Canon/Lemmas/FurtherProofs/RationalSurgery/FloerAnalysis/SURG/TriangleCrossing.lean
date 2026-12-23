/-
One crossing of a thin family in the window of a crossing of the coarse picture.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand

/-!
# The crossing in a window

An interval of the parameters of a closed curve contains one point of the coarse picture, where
the curve crosses the axis of local coordinates.  Every thin family that is a small graph in these
coordinates and misses a compact set off the coarse picture meets the curve in the interval in
exactly one point, inside and transversally.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

/-- Transversality is a non-zero area of the velocities. -/
theorem im_conj_mul_eq_signedArea (u v : ℂ) : (conj u * v).im = signedArea u v := by
  simp [signedArea]
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

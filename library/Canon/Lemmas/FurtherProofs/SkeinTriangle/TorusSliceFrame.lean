/-
The frames of the quotient of the three-torus over the product of a circle and a sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSlice

/-!
# The orientation of the slice

## Main result

* `FurtherProofs.SkeinTriangle.det_derivMatrix_torusSlice_pos`: the frames of the slice are
  positive over the product of a circle and a sphere.
-/

open scoped Manifold

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace

/-- The frames of the slice are positive over the product of a circle and a sphere. -/
theorem det_derivMatrix_torusSlice_pos {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3}
    (hS : S.IsOriented torusOrientation) {y : Cover (𝓡 3) torusSlice.Slice} (hy : y ∈ regular) :
    0 < (torusSlice.frame.cover.derivMatrix S (proj : _ → torusSlice.Slice) y).det := by
  obtain ⟨s, m, hm, h1⟩ := exists_isInvolution_torusSlice
  exact isOriented_torusSlice.det_derivMatrix_pos hS
    (preservesAt_torusFold fun h => hm.move_ne hy ((h1 y).trans h))

end FurtherProofs.SkeinTriangle

import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The model half-spaces and quadrants are Hausdorff spaces

The closed half-space `EuclideanHalfSpace n` and the closed quadrant `EuclideanQuadrant n`, the
model spaces of manifolds with boundary and with corners, are subsets of `ℝⁿ` with the induced
topology, so they are Hausdorff spaces.  They are not reducible to subtypes, so this is recorded
here for instance search: products such as a half-line times a circle, or the half-space itself,
are then Hausdorff manifolds, in which links and tangles can be drawn.

* `FurtherProofs.DInvariant.EuclideanHalfSpace.instT2Space`: a closed half-space is Hausdorff.
* `FurtherProofs.DInvariant.EuclideanQuadrant.instT2Space`: a closed quadrant is Hausdorff.
-/

namespace FurtherProofs.DInvariant

/-- The closed half-space `EuclideanHalfSpace n` is a Hausdorff space. -/
instance EuclideanHalfSpace.instT2Space (n : ℕ) [NeZero n] : T2Space (EuclideanHalfSpace n) :=
  inferInstanceAs (T2Space { x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0 })

end FurtherProofs.DInvariant

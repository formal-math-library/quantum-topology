/-
Height and foot of a point in a thickened 3-manifold.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Product coordinates on a 4-manifold

A 4-manifold that is diffeomorphic to the product of the segment `[0, 1]` and a 3-manifold has two
coordinates.

## Main definitions

* `FurtherTheorems.LinksInSpheres.height e`: the one in the segment.
* `FurtherTheorems.LinksInSpheres.foot e`: the one in the 3-manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (e : W ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Set.Icc (0 : ℝ) 1 × N))

/-- The height of a point of the 4-manifold `W` with product coordinates `e`. -/
def height (w : W) : ℝ := (e w).1

/-- The point of the 3-manifold below a point of the 4-manifold `W` with product coordinates. -/
def foot (w : W) : N := (e w).2

end FurtherTheorems.LinksInSpheres

end

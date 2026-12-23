/-
The flat three-torus as a closed connected oriented three-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.InstantonFloer.TorusAxis

/-!
# The flat three-torus as a closed oriented three-manifold

* `InstantonFloer.TorusAxis.manifold`: the torus `ℝ³ / ℤ³` with the orientation of chart signs
  `1`, as an `InstantonFloer.OrientedThreeManifold`.
-/

namespace InstantonFloer.TorusAxis

open scoped Manifold ContDiff
open Manifold (FlatTorus)

/-- The flat three-torus `ℝ³ / ℤ³`, compact, Hausdorff and connected, with its orientation by
chart signs, as a closed connected oriented three-manifold. -/
noncomputable def manifold : OrientedThreeManifold :=
  haveI := connectedSpace
  { Y := FlatTorus 3
    orientation := orientation }

/-- The points of the manifold are the points of the flat three-torus. -/
theorem manifold_Y : manifold.Y = FlatTorus 3 :=
  rfl

end InstantonFloer.TorusAxis

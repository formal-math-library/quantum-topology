/-
The flat three-torus as a closed oriented manifold in the sense of collared bordisms.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The flat three-torus as an end of collared bordisms

* `InstantonFloer.TorusAxis.closedManifold`: the torus `ℝ³ / ℤ³` with its flat orientation, as a
  closed oriented manifold in the sense of collared bordisms.  The cylinder over it,
  `BordismB.cylinder InstantonFloer.TorusAxis.closedManifold`, has the points of
  `[0, 1] × ℝ³ / ℤ³`.
-/

open scoped Manifold
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusAxis

/-- The flat three-torus with its flat orientation, as a closed oriented manifold in the sense
of collared bordisms. -/
def closedManifold : BordismB.ClosedOrientedManifold 3 where
  carrier := FlatTorus 3
  orientation := Manifold.FlatTorus.orientation 3

end InstantonFloer.TorusAxis

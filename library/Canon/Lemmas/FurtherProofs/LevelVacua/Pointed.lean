/-
The vacua of pointed curves of a marked surface are finite-dimensional.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Components.Finite
import Canon.Lemmas.FurtherProofs.LevelVacua.Vacua

/-!
# Vacua of pointed curves

The Laurent tails of functions have finite codimension on every compact Riemann surface, connected
or not, with any number of marked points.  So the vacua of a pointed curve are finite-dimensional.

## Main results

* `LevelVacua.finiteDimensional_vacua`: finite-dimensional vacua.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT LieAlgebra FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

/-- **The vacua of a pointed curve are finite-dimensional.** -/
theorem finiteDimensional_vacua {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (l : S.points → D.Label) : FiniteDimensional ℂ (vacua D c l) := by
  unfold vacua
  let := Classical.decEq (PointIndex S m)
  exact finiteDimensional_dualAnnihilator D c.insertion (pointWeight D l)

/-- On a connected curve with at least one point the vacua of a pointed curve are the vacua of
the insertion of its points. -/
theorem vacua_eq_conformalBlocks {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    [ConnectedSpace c.complexStructure.Curve] [Nonempty (PointIndex S m)]
    (l : S.points → D.Label) :
    haveI := Classical.decEq (PointIndex S m)
    vacua D c l = conformalBlocks c.insertion fun i => D.rep (pointWeight D l i) := rfl

end LevelVacua

end

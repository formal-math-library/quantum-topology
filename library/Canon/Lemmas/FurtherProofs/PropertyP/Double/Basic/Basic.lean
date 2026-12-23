/-
The double of a manifold along two levels of a map to the circle.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Fold

/-!
# The double of a map to the circle

* `FurtherProofs.PropertyP.IsFold.Double`: the double of the region where the angle from `-1` is
  at most `r`.
* `FurtherProofs.PropertyP.IsFold.proj`: the projection of the double.
* `FurtherProofs.PropertyP.IsFold.height`: the height of the double.
* `FurtherProofs.PropertyP.IsFold.angle`: the map of the double to the circle, `(t + iu) / r`.
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

open Set Filter Topology Complex Bundle
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {E : N → ℂ} {r : ℝ}

namespace IsFold

variable (H : IsFold n E r)
include H

/-- The double of the region where the angle from `-1` is at most `r`. -/
abbrev Double (H : IsFold n E r) : Type _ := H.regularZero.Double

/-- The projection of the double. -/
abbrev proj : H.Double → N := H.regularZero.proj

/-- The height of the double. -/
abbrev height : H.Double → ℝ := H.regularZero.height

/-- The map of the double to the circle, `(t + iu) / r`. -/
def angle (p : H.Double) : ℂ := ⟨H.height p / r, arg (-E (H.proj p)) / r⟩

end IsFold

end FurtherProofs.PropertyP

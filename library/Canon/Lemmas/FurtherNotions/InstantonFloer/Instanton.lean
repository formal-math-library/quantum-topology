/-
Perturbed instantons on the cylinder and trajectories of the perturbed Chern-Simons functional.
-/
import Canon.FurtherNotions.InstantonFloer.Instanton

/-!
# Instantons and trajectories

The trajectories of the perturbed functional in a frame of the orientation `o` are the perturbed
instantons on the cylinder over the manifold with the orientation `-o`.

## Main results

* `FurtherNotions.InstantonFloer.isInstanton_opposite_iff`: instantons for `-o` are the trajectories.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed

namespace FurtherNotions.InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- For the orientation of the frame the field is that of the perturbed functional. -/
theorem orientedField_self (A : Form M) : orientedField P π o A = vectorField P π A := by
  funext a x
  simp [orientedField]

/-- For the opposite orientation it is minus the field of the perturbed functional. -/
theorem orientedField_opposite (A : Form M) :
    orientedField P π (-o) A = -vectorField P π A := by
  funext a x
  have : (-o).toFun x ≠ o.toFun x := (Module.Ray.ne_neg_self (o.toFun x)).symm
  simp [orientedField, this]

/-- The instantons for the orientation opposite to that of the frame are the trajectories of the
perturbed functional. -/
theorem isInstanton_opposite_iff {α β : Form M} {A : ℝ → Form M} :
    IsInstanton P π (-o) α β A ↔ IsFlowLine P π α β A := by
  simp only [IsInstanton, IsFlowLine, orientedField_opposite, Pi.neg_apply, ← sub_eq_add_neg,
    sub_eq_zero]

end FurtherNotions.InstantonFloer

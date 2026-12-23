/-
Two elements of one family with different gradients.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.DiagonalPath

/-!
# A perturbation whose gradient differs from that of the zero one

The axis perturbation of the flat torus moves a diagonal connection, the zero element of the same
family moves none.  So equations which take the one for the other have different solutions.

* `GaugeAnalysis.TorusTrajectory.exists_gradient_ne_gradient_zero`: such a family and connection.
-/

open scoped Manifold ContDiff Quaternion
open Manifold (FlatTorus)
open InstantonFloer.Closed
open SingularInstanton (imUnit re_imUnit norm_imUnit)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- **The gradient tells an element from zero**: for some family on the flat torus an element and
the zero element have different gradients at some connection. -/
theorem exists_gradient_ne_gradient_zero :
    ∃ (P : PerturbationFamily torusModel) (π : P.Element) (A : Form (FlatTorus 3)),
      IsConnection A ∧ P.gradient π A ≠ P.gradient P.zero A := by
  obtain ⟨P, π, hπ⟩ := exists_isAxisPerturbation
  refine ⟨P.toPerturbationFamily, π, diagForm (1 / 16), isConnection_diagForm _, fun h => ?_⟩
  have hx := congrFun (congrFun h 0) (Manifold.FlatTorus.proj 0)
  rw [gradient_eq hπ (isConnection_diagForm _)] at hx
  dsimp only at hx
  rw [traceField_axisHolonomy_const (isConnection_diagForm _) 0 (re_imUnit 0) (norm_imUnit 0)
    (s := 1 / 16) (by norm_num) (fun _ => rfl)] at hx
  have hz : P.toPerturbationFamily.gradient P.toPerturbationFamily.zero (diagForm (1 / 16)) 0
      (Manifold.FlatTorus.proj 0) = 0 := by
    simp [PerturbationFamily.gradient, PerturbationFamily.zero]
  rw [hz] at hx
  have hn := congrArg (fun q : ℍ[ℝ] => ‖q‖) hx
  simp [norm_smul, norm_imUnit, slope, rate] at hn

end GaugeAnalysis.TorusTrajectory

end

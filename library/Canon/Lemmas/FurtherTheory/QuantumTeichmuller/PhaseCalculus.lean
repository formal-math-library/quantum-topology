import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger

/-!
# The functional calculus of a multiplication operator

## Main results

* `Schrodinger.coeFn_functionalCalculus_phase`: where the group multiplies by `exp (i t a)`, the
  operator `f(A)` multiplies by `f ∘ a`.
-/

open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- If the members of a unitary group multiply by `exp (i t a)`, `a` a continuous function, then
the operator `f(A)` multiplies by `f ∘ a`. -/
theorem coeFn_functionalCalculus_phase {U : ℝ → L2 I →L[ℂ] L2 I} (hU : UnitaryGroup U)
    {a : C(I → ℝ, ℝ)} (ha : ∀ t, U t = phase (t • a)) (f : ℝ →ᵇ ℂ) (g : L2 I) :
    (hU.functionalCalculus f g : (I → ℝ) → ℂ) =ᵐ[volume] fun x => f (a x) * g x := by
  rw [UnitaryGroup.functionalCalculus_eq_calculus]
  obtain ⟨P, ⟨C, hC⟩, hf⟩ := TrigPoly.exists_tendsto f
  have key : ∀ R : AddMonoidAlgebra ℂ ℝ,
      (hU.trigOp R g : (I → ℝ) → ℂ) =ᵐ[volume] fun x => TrigPoly.eval R (a x) * g x := fun R => by
    induction R using AddMonoidAlgebra.induction_linear with
    | zero => exact .of_forall fun x => by simp
    | add R S hR hS =>
      rw [map_add, add_apply]
      filter_upwards [hR, hS, Lp.coeFn_add (hU.trigOp R g) (hU.trigOp S g)] with x h1 h2 h3
      rw [h3, Pi.add_apply, h1, h2, map_add, BoundedContinuousFunction.add_apply, add_mul]
    | single t w =>
      rw [UnitaryGroup.trigOp_single, smul_apply, ha]
      filter_upwards [Lp.coeFn_smul w (phase (t • a) g), coeFn_phase (t • a) g] with x h1 h2
      simp [h1, h2, TrigPoly.eval_single, mul_assoc]
  obtain ⟨s, hs, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hU.tendsto_trigOp hC hf g)).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun n => key (P n)] with x h1 h2
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 (((hf (a x)).comp hs.tendsto_atTop).mul_const (g x))

end Schrodinger

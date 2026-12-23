/-
Finite groups as reductive algebraic groups.
-/
import Canon.Lemmas.Hamiltonian.PlaneGroup
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReductiveProduct

/-!
# Finite groups are reductive

## Main results

* `FurtherTheorems.MooreTachikawa.isReductive_constantGroup`: finite groups are reductive.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianWitness

namespace FurtherTheorems.MooreTachikawa

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra in
/-- A finite group is reductive: functions are averaged over it. -/
theorem isReductive_constantGroup (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    IsReductive ℂ (constantGroup Γ).functions := by
  have hΓ : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let μ : (Γ → ℂ) →ₗ[ℂ] ℂ := (Fintype.card Γ : ℂ)⁻¹ • ∑ g, LinearMap.proj g
  have hμ (f : Γ → ℂ) : μ f = (Fintype.card Γ : ℂ)⁻¹ * ∑ g, f g := by simp [μ]
  have key (t : (Γ → ℂ) ⊗[ℂ] (Γ → ℂ)) (x : Γ) : TensorProduct.rid ℂ (Γ → ℂ) (μ.lTensor _ t) x =
      μ fun y ↦ Algebra.TensorProduct.lift (Pi.evalAlgHom ℂ (fun _ : Γ ↦ ℂ) x)
        (Pi.evalAlgHom ℂ (fun _ : Γ ↦ ℂ) y) (fun _ _ ↦ Commute.all _ _) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp [hμ]
    | add s t hs ht => simp [hs, ht, hμ, Finset.sum_add_distrib, mul_add]
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul, hμ,
        Algebra.TensorProduct.lift_tmul, Pi.evalAlgHom_apply, ← Finset.mul_sum]
      ring
  have : RightComodule.IsNormalizedIntegral (H := (constantGroup Γ).functions) μ :=
    ⟨(hμ 1).trans (by simp [hΓ]), fun f ↦ funext fun x ↦ by
      refine (key _ x).trans ((hμ _).trans ((congrArg ((Fintype.card Γ : ℂ)⁻¹ * ·)
        (Finset.sum_congr rfl fun y _ ↦ Hadic.FunctionMonoid.lift_eval_comul f x y)).trans ?_))
      refine (congrArg ((Fintype.card Γ : ℂ)⁻¹ * ·)
        (Fintype.sum_equiv (Equiv.mulLeft x) _ f fun y ↦ rfl)).trans ?_
      exact ((hμ f).symm.trans (mul_one (μ f)).symm)⟩
  exact SatakeCategory.isReductive_of_isActSemisimple
    (isActSemisimple_of_isNormalizedIntegral this)

end FurtherTheorems.MooreTachikawa

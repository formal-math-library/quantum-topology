/-
Equations on the cylinder that turn between complex linear limits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.ShiftedLoops

/-!
# Equations that turn between complex linear limits

If a loop is complex linear, then the equation on the cylinder from the loop to its complex linear
part differs from it by a function of the time. It is uniquely solvable without further unknowns and
equations, and its sign is one.

## Main results

* `FarFloer.Taubes.limit_turningSystem`: the limits.
* `FarFloer.Taubes.AreLoopSigns.turningSystem`: the sign.
-/

open Complex EmbeddedContact Set
open FurtherProofs.InstantonKnot (BorderFunction)

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {c δ : ℝ} {τ τ' : ℤˣ} {A : ℝ → ℂ →L[ℝ] ℂ} {b : ValueBorder (ℝ × ℝ)}

theorem limit_turningSystem : (turningSystem c δ τ A b).limit τ' =
    if τ' = τ then A else fun t => complexPart (A t) - (δ * c) • .id ℝ ℂ := by
  funext t
  simp only [turningSystem]
  split_ifs
  · rfl
  · module

theorem complexPart_sub_smul_commutes (L : ℂ →L[ℝ] ℂ) (x : ℝ) (z : ℂ) :
    (complexPart L - x • .id ℝ ℂ) (I * z) = I * (complexPart L - x • .id ℝ ℂ) z := by
  simp only [sub_apply, complexPart_commutes, smul_apply, ContinuousLinearMap.id_apply, real_smul]
  ring

theorem limit_turningSystem_commutes (h : τ' ≠ τ) (t : ℝ) (z : ℂ) :
    (turningSystem c δ τ A b).limit τ' t (I * z) = I * (turningSystem c δ τ A b).limit τ' t z := by
  rw [limit_turningSystem, if_neg h]
  exact complexPart_sub_smul_commutes _ _ _

private theorem complexPart_eq_self {L : ℂ →L[ℝ] ℂ} (h : ∀ z, L (I * z) = I * L z) :
    complexPart L = L := by
  refine ContinuousLinearMap.ext fun z => ?_
  have h1 := h z
  simp only [complexPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]
  simp [mulI, h1, ← mul_assoc]
  ring

/-- **Equations that turn between complex linear limits.** -/
theorem AreLoopSigns.turningSystem
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ d) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hA : Ends.IsSymmetricLoop A) (hA' : ∀ t z, A t (I * z) = I * A t z)
    (h : ∀ x ∈ Icc 0 δ, IsNondegeneratePotential fun t => A t - (x * c) • .id ℝ ℂ) (τ : ℤˣ) :
    (turningSystem c δ τ A ⟨0, 0, Fin.elim0, Fin.elim0⟩).IsRegular ∧
      (turningSystem c δ τ A ⟨0, 0, Fin.elim0, Fin.elim0⟩).signBy σ₀ = 1 := by
  let x (s : ℝ) : ℝ := -(Real.smoothTransition (1 - (τ : ℤ) * (c * s)) * (δ * c))
  have h1 : Taubes.turningSystem c δ τ A ⟨0, 0, Fin.elim0, Fin.elim0⟩ =
      ⟨fun p => A p.2 + x p.1 • .id ℝ ℂ, fun σ t => A t + (if σ = τ then 0 else -(δ * c)) • .id ℝ ℂ,
        0, 0, Fin.elim0, Fin.elim0⟩ := by
    refine congrArg₂ (CylinderSystem.mk · · _) (funext fun p => ?_)
      (funext fun σ => funext fun t => ?_)
    · simp only [x, complexPart_eq_self (hA' _)]
      module
    · simp only [complexPart_eq_self (hA' _)]
      split_ifs <;> module
  have h2 : (Taubes.turningSystem c δ τ A ⟨0, 0, Fin.elim0, Fin.elim0⟩).IsRegular := by
    rw [h1]
    refine CylinderSystem.isRegular_add hA ?_ ⟨c⁻¹, fun σ s hs => ?_⟩ fun s => ?_
    · exact ((Real.smoothTransition.continuous.comp (by fun_prop)).mul continuous_const).neg
    · have h3 : 1 ≤ (σ : ℤ) * (c * s) := by
        rw [mul_left_comm, ← mul_inv_cancel₀ hc.ne']
        exact mul_le_mul_of_nonneg_left hs hc.le
      simp only [x]
      by_cases hστ : σ = τ
      · rw [if_pos hστ, ← hστ, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
          neg_zero]
      · rw [if_neg hστ, Int.units_ne_iff_eq_neg.1 (Ne.symm hστ),
          Real.smoothTransition.one_of_one_le (by push_cast; linarith), one_mul]
    · have h3 := h (Real.smoothTransition (1 - (τ : ℤ) * (c * s)) * δ)
        ⟨mul_nonneg (Real.smoothTransition.nonneg _) hδ,
          mul_le_of_le_one_left hδ (Real.smoothTransition.le_one _)⟩
      refine (congrArg IsNondegeneratePotential (funext fun t => ?_)).mp h3
      module
  refine ⟨h2, hσ.signBy_eq_one h2 (b := ⟨0, 0, Fin.elim0, Fin.elim0⟩)
    (congrArg₂ (ValueBorder.mk 0 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) fun p z => ?_⟩
  rw [h1]
  simp [hA']
  ring

end FarFloer.Taubes

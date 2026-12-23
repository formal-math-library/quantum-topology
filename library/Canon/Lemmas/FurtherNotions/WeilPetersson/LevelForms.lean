/-
Quadratic differentials on the modular curves of level two and three.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.EtaEight
import Canon.FurtherNotions.WeilPetersson
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Quadratic differentials of small level

The sphere with three punctures has no holomorphic quadratic differential besides zero, and on the
sphere with four punctures, the modular curve of level three, they are the multiples of `η⁸`.

## Main results

* `FurtherNotions.WeilPetersson.exists_eq_mul_etaEight`: level at most three.
* `FurtherNotions.WeilPetersson.eq_zero_of_gamma_two`: level two.
-/

open UpperHalfPlane ModularForm CongruenceSubgroup Asymptotics Matrix.SpecialLinearGroup
open scoped MatrixGroups Real Manifold Pointwise

namespace FurtherNotions.WeilPetersson

variable {S : Type*} {p : ℍ → S} {N : ℕ}

/-- A quadratic differential of level `N` decays like `exp (-2 π y / N)` at every cusp. -/
theorem slash_isBigO_exp [NeZero N]
    (h : ∀ γ ∈ Gamma N, map (Int.castRingHom ℝ) γ ∈ deckGroup p) (φ : QuadraticDifferential p)
    (γ : SL(2, ℤ)) :
    (⇑φ ∣[(4 : ℤ)] γ) =O[atImInfty] fun τ => Real.exp (-2 * π * τ.im / N) := by
  refine CuspFormClass.exp_decay_atImInfty (CuspForm.translate φ (mapGL ℝ γ))
    (Nat.cast_pos.2 (NeZero.pos N)) ?_
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
  have h1 : mapGL ℝ (ModularGroup.T ^ (N : ℤ)) =
      Matrix.GeneralLinearGroup.upperRightHom (N : ℝ) := by
    ext i j
    rw [mapGL_coe_matrix, map_apply_coe, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp
  rw [← h1, ← map_mul, ← map_inv, ← map_mul]
  exact ⟨_, h _ ((Gamma_normal N).conj_mem _ (ModularGroup_T_pow_mem_Gamma N N dvd_rfl) γ), rfl⟩

/-- The function `η⁸` decays like `exp (-2 π y / 3)`. -/
theorem exp_isBigO_etaEight :
    (fun τ : ℍ => Real.exp (-2 * π * τ.im / 3)) =O[atImInfty] etaEight := by
  refine IsBigO.of_pow three_ne_zero ?_
  convert! exp_isBigO_discriminant using 1
  · ext τ
    rw [Pi.pow_apply, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · ext τ
    rw [Pi.pow_apply, etaEight, discriminant, ← pow_mul]

/-- **Quadratic differentials of level at most three** are multiples of `η⁸`. -/
theorem exists_eq_mul_etaEight [NeZero N] (hN : N ≤ 3)
    (h : ∀ γ ∈ Gamma N, map (Int.castRingHom ℝ) γ ∈ deckGroup p) (φ : QuadraticDifferential p) :
    ∃ c : ℂ, ∀ z, φ z = c * etaEight z := by
  suffices ∃ F : ModularForm (Gamma N ⊓ Gamma 3 : Subgroup SL(2, ℤ)) 0,
      ∀ z, F z = φ z / etaEight z by
    obtain ⟨F, hF⟩ := this
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F
    refine ⟨c, fun z => ?_⟩
    rw [← div_eq_iff (etaEight_ne_zero z), ← hF, hc]
    rfl
  have hφ (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma N) : ⇑φ ∣[(4 : ℤ)] γ = φ :=
    SlashInvariantFormClass.slash_action_eq φ _ (Subgroup.mem_map_of_mem _ (h γ hγ))
  have hF (γ : SL(2, ℤ)) (z : ℍ) : ((fun z => φ z / etaEight z) ∣[(0 : ℤ)] γ) z =
      (⇑φ ∣[(4 : ℤ)] γ) z / (etaEight ∣[(4 : ℤ)] γ) z := by
    have h1 := denom_ne_zero γ z
    have h2 := etaEight_ne_zero (γ • z)
    simp only [SL_slash_apply]
    field_simp
    simp
  refine ⟨⟨⟨fun z => φ z / etaEight z, ?_⟩, ?_, ?_⟩, fun z => rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    ext z
    refine (hF γ z).trans ?_
    rw [hφ γ hγ.1, etaEight_slash_gamma hγ.2]
  · exact UpperHalfPlane.mdifferentiable_iff.2 ((UpperHalfPlane.mdifferentiable_iff.1 φ.holo').div
      (UpperHalfPlane.mdifferentiable_iff.1 mdifferentiable_etaEight) fun z _ => etaEight_ne_zero _)
  · intro c hc
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc').2 fun γ _ => ?_
    have hO : (⇑φ ∣[(4 : ℤ)] γ) =O[atImInfty] etaEight := by
      refine ((slash_isBigO_exp h φ γ).trans (.of_bound 1 (.of_forall fun τ => ?_))).trans
        exp_isBigO_etaEight
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_exp]
      have h1 : (N : ℝ) ≤ 3 := by exact_mod_cast hN
      have h2 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
      have h3 : 0 < 2 * π * τ.im := by positivity
      rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      gcongr
    obtain ⟨C, hC⟩ := hO.bound
    refine .of_bound C (hC.mono fun z hz => ?_)
    rw [hF, etaEight_slash, norm_div, Pi.smul_apply, norm_smul, ZMod.stdAddChar_apply,
      Circle.norm_coe, one_mul, Pi.one_apply, norm_one, mul_one,
      div_le_iff₀ (norm_pos_iff.2 (etaEight_ne_zero z))]
    exact hz

/-- **The sphere with three punctures** has no quadratic differentials. -/
theorem eq_zero_of_gamma_two (h : ∀ γ ∈ Gamma 2, map (Int.castRingHom ℝ) γ ∈ deckGroup p)
    (φ : QuadraticDifferential p) : φ = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_mul_etaEight (by norm_num) h φ
  have hT : ModularGroup.T ^ (2 : ℤ) ∈ Gamma 2 := ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl
  have h1 : ⇑φ ∣[(4 : ℤ)] (ModularGroup.T ^ (2 : ℤ)) = φ :=
    SlashInvariantFormClass.slash_action_eq φ _ (Subgroup.mem_map_of_mem _ (h _ hT))
  have h2 : ⇑φ = c • etaEight := funext hc
  rw [h2, SL_smul_slash, etaEight_slash] at h1
  have h3 : ZMod.stdAddChar (cubicExponent (ModularGroup.T ^ (2 : ℤ))) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.ne_iff,
      cubicExponent, ModularGroup.coe_T_zpow]
    decide
  have h4 : c = 0 := by
    by_contra h0
    exact h3 (mul_right_cancel₀ (etaEight_ne_zero I)
      ((mul_left_cancel₀ h0 (congr_fun h1 I)).trans (one_mul _).symm))
  exact DFunLike.coe_injective (h2.trans (by simp [h4]))

end FurtherNotions.WeilPetersson

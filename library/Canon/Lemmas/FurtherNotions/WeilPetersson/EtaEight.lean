/-
The eighth power of Dedekind's eta function is a cusp form of level three.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The eighth power of the eta function

The function `η⁸` has weight four for the modular group, up to a cubic character that is trivial on
the congruence group of level three.

## Main results

* `FurtherNotions.WeilPetersson.etaEight_slash`: the transformation law.
* `FurtherNotions.WeilPetersson.exists_etaEight_bound`: the function `|η⁸| y²` is bounded.
-/

open UpperHalfPlane ModularForm
open scoped MatrixGroups Real Manifold

namespace FurtherNotions.WeilPetersson

/-- The eighth power of Dedekind's eta function. -/
noncomputable def etaEight (z : ℍ) : ℂ :=
  η z ^ 8

/-- The function `η⁸` has no zeros. -/
theorem etaEight_ne_zero (z : ℍ) : etaEight z ≠ 0 :=
  pow_ne_zero 8 (eta_ne_zero z.im_pos)

/-- The function `η⁸` is holomorphic. -/
theorem mdifferentiable_etaEight : MDiff etaEight := by
  refine UpperHalfPlane.mdifferentiable_iff.2 (DifferentiableOn.congr (fun z hz =>
    ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8).differentiableWithinAt)
    fun z hz => ?_)
  simp [etaEight, ofComplex_apply_of_im_pos hz]

/-- The function `η⁸` is invariant under `z ↦ -1 / z`. -/
theorem etaEight_slash_S : etaEight ∣[(4 : ℤ)] ModularGroup.S = etaEight := by
  ext z
  have he : η (-(↑z)⁻¹) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.2
  have h1 (w : ℂ) : Complex.sqrt w ^ 8 = w ^ 4 := by
    have h2 : Complex.sqrt w ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero
    rw [show 8 = 2 * 4 from rfl, pow_mul, h2]
  have h0 := z.ne_zero
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S]
  simp [etaEight, he, mul_pow, h1]
  field_simp

/-- The eta function and the translation by `1`. -/
theorem eta_add_one (w : ℂ) : η (w + 1) = Complex.exp (2 * π * Complex.I / 24) * η w := by
  have h1 : Function.Periodic.qParam 1 (w + 1) = Function.Periodic.qParam 1 w := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  have h2 : Function.Periodic.qParam 24 (w + 1) =
      Complex.exp (2 * π * Complex.I / 24) * Function.Periodic.qParam 24 w := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, eta_q, h1, h2, mul_assoc]

/-- The translation by `1` multiplies `η⁸` by a cube root of unity. -/
theorem etaEight_slash_T :
    etaEight ∣[(4 : ℤ)] ModularGroup.T = ZMod.stdAddChar (1 : ZMod 3) • etaEight := by
  ext z
  have h : ZMod.stdAddChar (1 : ZMod 3) = Complex.exp (2 * π * Complex.I / 24) ^ 8 := by
    rw [← Complex.exp_nat_mul]
    convert! ZMod.stdAddChar_coe (N := 3) 1 using 2
    push_cast
    ring
  have h1 : ((1 : ℝ) +ᵥ z : ℍ) = (z : ℂ) + 1 := by simp [add_comm]
  rw [SL_slash_apply, modular_T_smul, ModularGroup.denom_apply, Pi.smul_apply, h, etaEight, h1,
    eta_add_one, mul_pow]
  simp [ModularGroup.T, etaEight]

/-- The exponent of the cubic character of the modular group. -/
def cubicExponent (γ : SL(2, ℤ)) : ZMod 3 :=
  (γ 0 0 + γ 1 1) * γ 1 0 - γ 0 1 * γ 1 1 * (γ 1 0 ^ 2 - 1)

/-- The determinant modulo three. -/
theorem det_mod_three (γ : SL(2, ℤ)) : (γ 0 0 : ZMod 3) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congr_arg (Int.cast : ℤ → ZMod 3) h

/-- The exponent is additive for the generator `S`. -/
theorem cubicExponent_mul_S (γ : SL(2, ℤ)) :
    cubicExponent (γ * ModularGroup.S) = cubicExponent γ := by
  have h := det_mod_three γ
  simp only [cubicExponent, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp
  generalize (γ 0 0 : ZMod 3) = a at *
  generalize (γ 0 1 : ZMod 3) = b at *
  generalize (γ 1 0 : ZMod 3) = c at *
  generalize (γ 1 1 : ZMod 3) = d at *
  revert a b c d
  decide

/-- The exponent is additive for the generator `T`. -/
theorem cubicExponent_mul_T (γ : SL(2, ℤ)) :
    cubicExponent (γ * ModularGroup.T) = cubicExponent γ + 1 := by
  have h := det_mod_three γ
  simp only [cubicExponent, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp
  generalize (γ 0 0 : ZMod 3) = a at *
  generalize (γ 0 1 : ZMod 3) = b at *
  generalize (γ 1 0 : ZMod 3) = c at *
  generalize (γ 1 1 : ZMod 3) = d at *
  revert a b c d
  decide

/-- **The transformation law of `η⁸`.** -/
theorem etaEight_slash (γ : SL(2, ℤ)) :
    etaEight ∣[(4 : ℤ)] γ = ZMod.stdAddChar (cubicExponent γ) • etaEight := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction_right with
  | one => simp [cubicExponent]
  | mul_right x y hx hy h =>
    rw [SlashAction.slash_mul, h, SL_smul_slash]
    rcases hy with rfl | rfl
    · rw [etaEight_slash_S, cubicExponent_mul_S]
    · rw [etaEight_slash_T, cubicExponent_mul_T, AddChar.map_add_eq_mul, mul_smul]
  | mul_inv_cancel x y hx hy h =>
    rw [SlashAction.slash_mul, h, SL_smul_slash]
    rcases hy with rfl | rfl
    · have h1 := cubicExponent_mul_S (x * ModularGroup.S⁻¹)
      have h2 := congr_arg (· ∣[(4 : ℤ)] ModularGroup.S⁻¹) etaEight_slash_S
      simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] at h2
      rw [inv_mul_cancel_right] at h1
      rw [← h2, h1]
    · have h1 := cubicExponent_mul_T (x * ModularGroup.T⁻¹)
      have h2 := congr_arg (· ∣[(4 : ℤ)] ModularGroup.T⁻¹) etaEight_slash_T
      simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
        SL_smul_slash] at h2
      rw [inv_mul_cancel_right] at h1
      rw [h1, AddChar.map_add_eq_mul, mul_smul, ← h2]

/-- The function `η⁸` is invariant under the congruence group of level three. -/
theorem etaEight_slash_gamma {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 3) :
    etaEight ∣[(4 : ℤ)] γ = etaEight := by
  obtain ⟨h1, h2, h3, h4⟩ := CongruenceSubgroup.Gamma_mem.1 hγ
  rw [etaEight_slash, cubicExponent, h1, h2, h3, h4]
  simp

/-- The cube of `η⁸` is the discriminant. -/
theorem norm_etaEight_pow (z : ℍ) : ‖etaEight z‖ ^ 3 = ‖discriminant z‖ := by
  rw [etaEight, discriminant, ← norm_pow, ← pow_mul]

/-- The function `η⁸` vanishes at the cusp. -/
theorem isZeroAtImInfty_etaEight : IsZeroAtImInfty etaEight := by
  refine isZeroAtImInfty_iff.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := isZeroAtImInfty_iff.1 discriminant_isZeroAtImInfty (ε ^ 3) (by positivity)
  exact ⟨A, fun z hz => le_of_pow_le_pow_left₀ three_ne_zero hε.le
    ((norm_etaEight_pow z).trans_le (hA z hz))⟩

/-- The function `|η⁸| y²` is bounded. -/
theorem exists_etaEight_bound : ∃ C, ∀ z : ℍ, ‖etaEight z‖ * z.im ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left 12 𝒮ℒ CuspForm.discriminant
    CuspForm.discriminant
  have h1 : 1 ≤ max C 1 := le_max_right _ _
  refine ⟨max C 1, fun z => le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (zero_le_one.trans h1) ?_⟩
  calc (‖etaEight z‖ * z.im ^ 2) ^ 6 = ‖petersson 12 discriminant discriminant z‖ := by
        simp only [petersson, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos z.im_pos, ← norm_etaEight_pow]
        norm_cast
        ring
    _ ≤ max C 1 := (hC z).trans (le_max_left _ _)
    _ ≤ max C 1 ^ 6 := le_self_pow₀ h1 (by norm_num)

end FurtherNotions.WeilPetersson

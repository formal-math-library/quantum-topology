/-
The inversion of a theta series with periodic coefficients.
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The inversion of a theta series with periodic coefficients

A function `f` on `ℤ/M` is the system of coefficients of the theta series `∑_k f k exp (π i k² τ /
M)`.  By Poisson summation its value at `-1 / τ` is that of the theta series whose coefficients are
the Fourier transform of `f`.

* `Published3.Links.ThetaInversion.tsum_inversion`: the transformation law.
-/

open Complex Real

namespace Published3.Links.ThetaInversion

variable {M : ℕ} [NeZero M]

/-- The terms of a theta series with bounded coefficients are summable. -/
theorem summable_mul_exp {τ : ℂ} (hτ : 0 < τ.im) {g : ℤ → ℂ} {C : ℝ} (hg : ∀ k, ‖g k‖ ≤ C) :
    Summable fun k : ℤ => g k * cexp (π * I * k ^ 2 * τ / M) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have him : (τ / M).im = τ.im / M := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
  have h := ((summable_jacobiTheta₂_term_iff 0 (τ / M)).2 (him ▸ div_pos hτ hM)).norm
  refine Summable.of_norm_bounded (h.mul_left C) fun k => ?_
  rw [norm_mul, jacobiTheta₂_term, mul_zero, zero_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hg k) (norm_nonneg _)

/-- The root of `i / (τ M)` for a point `τ` of the upper half-plane. -/
theorem cpow_half {τ : ℂ} (hτ : 0 < τ.im) :
    1 / (I / (τ * M)) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) * (√M : ℝ) * τ ^ (1 / 2 : ℂ) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; exact lt_irrefl _ hτ
  have hlog : Complex.log (I / (τ * M)) = π / 2 * I - Complex.log τ - Real.log M := by
    have e : cexp (π / 2 * I - Complex.log τ - Real.log M) = I / (τ * M) := by
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hτ0, Complex.exp_pi_div_two_mul_I,
        ← Complex.ofReal_exp, Real.exp_log hM, Complex.ofReal_natCast, div_div]
    have him : (π / 2 * I - Complex.log τ - Real.log M).im = π / 2 - τ.arg := by
      simp [Complex.log_im]
    have h1 := Complex.arg_lt_pi_iff.2 (Or.inr hτ.ne')
    have h2 : 0 ≤ τ.arg := Complex.arg_nonneg_iff.2 hτ.le
    rw [← e, Complex.log_exp]
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  have hne : I / (τ * M) ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero hτ0 hM0)
  have hs : ((√M : ℝ) : ℂ) = cexp (Real.log M * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM]
    push_cast
    rfl
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hτ0, hlog, one_div,
    ← Complex.exp_neg, hs, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The sum over the residue class of `-s`. -/
theorem tsum_residue (j : ZMod M) (E : ℤ → ℂ) :
    ∑' k : ℤ, (if ((-k : ℤ) : ZMod M) = j then E k else 0) =
      ∑' m : ℤ, E (m * M - j.val) := by
  have hM0 : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hinj : Function.Injective fun m : ℤ => m * M - j.val := fun m m' h =>
    mul_right_cancel₀ hM0 (sub_left_injective h)
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun m => if_pos ?_
    push_cast
    simp
  · intro k hk
    have hk' : ((-k : ℤ) : ZMod M) = j := by
      by_contra h
      exact hk (if_neg h)
    have h2 : ((k + j.val : ℤ) : ZMod M) = 0 := by
      rw [← hk']
      push_cast
      simp
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 h2
    exact ⟨m, by change m * M - _ = k; rw [mul_comm, ← hm]; ring⟩

/-- The theta series with the coefficients `exp (2 π i j k / M)` at `-1 / τ`. -/
theorem tsum_character (j : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' k : ℤ, ZMod.stdAddChar ((k : ZMod M) * j) * cexp (π * I * k ^ 2 * (-1 / τ) / M) =
      cexp (-(π * I / 4)) * (√M : ℝ) * τ ^ (1 / 2 : ℂ) *
        ∑' m : ℤ, cexp (π * I * ((m * M - j.val : ℤ) : ℂ) ^ 2 * τ / M) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; exact lt_irrefl _ hτ
  have hre : 0 < (I / (τ * M)).re := by
    have e : I / (τ * M) = (M⁻¹ : ℝ) * (I * τ⁻¹) := by
      push_cast
      field_simp
    rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.inv_im, neg_div, neg_neg]
    exact mul_pos (inv_pos.2 hM) (div_pos hτ (Complex.normSq_pos.2 hτ0))
  have h := Complex.tsum_exp_neg_quadratic hre (I * j.val / M)
  rw [cpow_half hτ] at h
  refine (tsum_congr fun k => ?_).trans (h.trans (congrArg _ (tsum_congr fun m => ?_)))
  · have h1 := ZMod.stdAddChar_coe (N := M) (k * j.val)
    push_cast at h1
    rw [ZMod.natCast_zmod_val] at h1
    rw [h1, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  · congr 1
    have e1 : -(π : ℂ) / (I / (τ * M)) = π * I * τ * M := by
      rw [div_div_eq_mul_div, div_eq_iff I_ne_zero]
      linear_combination -(π * τ * M : ℂ) * Complex.I_sq
    have e2 : (m : ℂ) + I * (I * j.val / M) = (m * M - j.val) / M := by
      field_simp
      linear_combination (j.val : ℂ) * Complex.I_sq
    rw [e1, e2]
    push_cast
    field_simp

/-- **The inversion of a theta series.**  The theta series at `-1 / τ` with the coefficients
`exp (π i / 4) M^(-1/2) ∑_y exp (2 π i k y / M) f y` is `√τ` times the theta series at `τ` with the
coefficients `f`. -/
theorem tsum_inversion (f : ZMod M → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' k : ℤ, (cexp (π * I / 4) / (√M : ℝ) * ∑ y, ZMod.stdAddChar ((k : ZMod M) * y) * f y) *
        cexp (π * I * k ^ 2 * (-1 / τ) / M) =
      τ ^ (1 / 2 : ℂ) * ∑' k : ℤ, f k * cexp (π * I * k ^ 2 * τ / M) := by
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at hτ; exact lt_irrefl _ hτ
  have hτ' : 0 < (-1 / τ).im := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.2 hτ0)
  have hs : ((√M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos M)))
  have hL : ∑' k : ℤ, (cexp (π * I / 4) / (√M : ℝ) *
      ∑ y, ZMod.stdAddChar ((k : ZMod M) * y) * f y) * cexp (π * I * k ^ 2 * (-1 / τ) / M) =
      ∑ y, cexp (π * I / 4) / (√M : ℝ) * f y * ∑' k : ℤ, ZMod.stdAddChar ((k : ZMod M) * y) *
        cexp (π * I * k ^ 2 * (-1 / τ) / M) := by
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun y _ => (summable_mul_exp (C := 1) hτ' fun k =>
      (AddChar.norm_apply _ _).le).mul_left _]
    refine tsum_congr fun k => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hR : ∑' k : ℤ, f k * cexp (π * I * k ^ 2 * τ / M) =
      ∑ y, f y * ∑' m : ℤ, cexp (π * I * ((m * M - y.val : ℤ) : ℂ) ^ 2 * τ / M) := by
    simp only [← tsum_residue _ fun k => cexp (π * I * (k : ℂ) ^ 2 * τ / M), ← tsum_mul_left]
    rw [← Equiv.tsum_eq (Equiv.neg ℤ), ← Summable.tsum_finsetSum]
    · refine tsum_congr fun k => ?_
      simp only [Equiv.neg_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      push_cast
      rw [neg_sq]
    · intro y _
      refine Summable.congr (summable_mul_exp (M := M) hτ (C := ‖f y‖)
        (g := fun k : ℤ => if ((-k : ℤ) : ZMod M) = y then f y else 0) fun k => ?_) fun k => ?_
      · split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      · split_ifs <;> simp
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_character y hτ]
  have hc : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  generalize ∑' m : ℤ, cexp (π * I * ((m * M - y.val : ℤ) : ℂ) ^ 2 * τ / M) = S
  field_simp
  linear_combination (f y * τ ^ (1 / 2 : ℂ) * S) * hc

end Published3.Links.ThetaInversion

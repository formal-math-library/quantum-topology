/-
Logarithms of the entries of diagonal frames of conormal planes.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Angles of diagonal frames

The frame of a conormal plane in the direction of an axis is diagonal with the entries
`x² - (σ + i) (1 - m x²)`.  They have a logarithm that is smooth in all parameters, and the angle by
which it turns from one end of a chord to the other is known up to multiples of `π`.

## Main definitions

* `ScaledHalfPlane.turnedEntry`, `ScaledHalfPlane.frameLog`: the logarithm.

## Main results

* `ScaledHalfPlane.floor_first`, `ScaledHalfPlane.floor_second`: the angles.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ScaledHalfPlane

/-- The number `(x² / (σ + i) + m x² - 1) i`. -/
def turnedEntry (σ m x : ℝ) : ℂ :=
  ⟨x ^ 2 / (σ ^ 2 + 1), x ^ 2 * σ / (σ ^ 2 + 1) + (m * x ^ 2 - 1)⟩

/-- The number has a logarithm. -/
theorem turnedEntry_mem (σ m x : ℝ) : turnedEntry σ m x ∈ Complex.slitPlane := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inr (by simp [turnedEntry])
  · exact Or.inl (by simp only [turnedEntry]; positivity)

/-- The number `σ + i` has a logarithm. -/
theorem add_I_mem (σ : ℝ) : (σ + Complex.I : ℂ) ∈ Complex.slitPlane :=
  Or.inr (by simp)

/-- A logarithm of the entry `x² - (σ + i) (1 - m x²)` of a diagonal frame. -/
def frameLog (σ m x : ℝ) : ℂ :=
  Complex.log (σ + Complex.I) + Complex.log (turnedEntry σ m x) - (Real.pi / 2 : ℝ) * Complex.I

/-- It is a logarithm. -/
theorem exp_frameLog (σ m x : ℝ) :
    Complex.exp (frameLog σ m x) = x ^ 2 - (σ + Complex.I) * (1 - m * x ^ 2) := by
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h2 : (σ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  rw [frameLog, Complex.exp_sub, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero
    (add_I_mem σ)), Complex.exp_log (Complex.slitPlane_ne_zero (turnedEntry_mem σ m x)), h1,
    div_eq_iff Complex.I_ne_zero]
  refine Complex.ext ?_ ?_
  · simp [turnedEntry, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    field_simp
    ring
  · simp [turnedEntry, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    field_simp
    ring

/-- The argument of an entry. -/
theorem im_frameLog (σ m x : ℝ) : (frameLog σ m x).im =
    (σ + Complex.I : ℂ).arg + (turnedEntry σ m x).arg - Real.pi / 2 := by
  simp [frameLog, Complex.log_im]

/-- The logarithm depends smoothly on the parameters. -/
theorem contDiff_frameLog {σ m x : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hm : ContDiff ℝ ∞ m)
    (hx : ContDiff ℝ ∞ x) : ContDiff ℝ ∞ fun θ => frameLog (σ θ) (m θ) (x θ) := by
  have h1 : ContDiff ℝ ∞ fun θ => (σ θ + Complex.I : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp hσ).add contDiff_const
  have h2 : ContDiff ℝ ∞ fun θ => turnedEntry (σ θ) (m θ) (x θ) := by
    have h3 : ContDiff ℝ ∞ fun θ => x θ ^ 2 / (σ θ ^ 2 + 1) :=
      (hx.pow 2).div ((hσ.pow 2).add contDiff_const) fun θ => by positivity
    have h4 : ContDiff ℝ ∞ fun θ => x θ ^ 2 * σ θ / (σ θ ^ 2 + 1) + (m θ * x θ ^ 2 - 1) :=
      (((hx.pow 2).mul hσ).div ((hσ.pow 2).add contDiff_const) fun θ => by positivity).add
        ((hm.mul (hx.pow 2)).sub contDiff_const)
    exact Complex.equivRealProdCLM.symm.contDiff.comp (h3.prodMk h4)
  have h3 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h : ∀ θ, f θ ∈ Complex.slitPlane) :
      ContDiff ℝ ∞ fun θ => Complex.log (f θ) := contDiff_iff_contDiffAt.2 fun θ =>
    ((Complex.contDiffAt_log (h θ)).restrict_scalars ℝ).comp θ hf.contDiffAt
  exact ((h3 h1 fun θ => add_I_mem _).add (h3 h2 fun θ => turnedEntry_mem _ _ _)).sub contDiff_const

/-- The value at an entry that ends in a fibre. -/
theorem turnedEntry_zero (σ m : ℝ) : turnedEntry σ m 0 = -Complex.I := by
  refine Complex.ext ?_ ?_ <;> simp [turnedEntry]

/-- The argument of `ℓ + i`. -/
theorem arg_add_I_mem {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (ℓ + Complex.I : ℂ).arg ∈ Ioo 0 (Real.pi / 2) := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by simp)) fun h => ?_,
    (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hℓ)))).2⟩
  simpa using (Complex.arg_eq_zero_iff.1 h.symm).2

/-- The argument of the turned entry is at most `π / 2`. -/
theorem abs_arg_turnedEntry_le (σ m x : ℝ) : |(turnedEntry σ m x).arg| ≤ Real.pi / 2 :=
  Complex.abs_arg_le_pi_div_two_iff.2 (by simp only [turnedEntry]; positivity)

/-- The angle of the first entry. -/
theorem floor_first {ℓ m m' x : ℝ} (hℓ : 0 < ℓ) (h : x ^ 2 + ℓ * (1 - m * x ^ 2) ≠ 0) :
    Real.sin ((frameLog 0 m x).im - (frameLog ℓ m' 0).im) ≠ 0 ∧
      ⌊((frameLog 0 m x).im - (frameLog ℓ m' 0).im) / Real.pi⌋ + 1 =
        if x ^ 2 + ℓ * (1 - m * x ^ 2) < 0 then 2 else 1 := by
  have hr := Complex.slitPlane_ne_zero (turnedEntry_mem 0 m x)
  have hp := Complex.slitPlane_ne_zero (add_I_mem ℓ)
  obtain ⟨h1, h2⟩ := arg_add_I_mem hℓ
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_arg_turnedEntry_le 0 m x)
  have h5 : (frameLog 0 m x).im - (frameLog ℓ m' 0).im =
      (turnedEntry 0 m x).arg - (ℓ + Complex.I : ℂ).arg + Real.pi := by
    rw [im_frameLog, im_frameLog, turnedEntry_zero, Complex.arg_neg_I, Complex.ofReal_zero,
      zero_add, Complex.arg_I]
    ring
  have h6 : Real.sin ((turnedEntry 0 m x).arg - (ℓ + Complex.I : ℂ).arg + Real.pi) =
      (x ^ 2 + ℓ * (1 - m * x ^ 2)) / (‖turnedEntry 0 m x‖ * ‖(ℓ + Complex.I : ℂ)‖) := by
    rw [Real.sin_add_pi, Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hr,
      Complex.cos_arg hp]
    simp [turnedEntry]
    ring
  have h7 : 0 < ‖turnedEntry 0 m x‖ * ‖(ℓ + Complex.I : ℂ)‖ :=
    mul_pos (norm_pos_iff.2 hr) (norm_pos_iff.2 hp)
  rw [h5, h6]
  refine ⟨div_ne_zero h h7.ne', ?_⟩
  set u := (turnedEntry 0 m x).arg - (ℓ + Complex.I : ℂ).arg + Real.pi with hu
  split_ifs with h8
  · have h9 : Real.sin u < 0 := h6 ▸ div_neg_of_neg_of_pos h8 h7
    have h10 : Real.pi < u := by
      by_contra h11
      exact h9.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (not_lt.1 h11))
    have h11 : ⌊u / Real.pi⌋ = 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
      push_cast
      constructor <;> linarith
    rw [h11]
    norm_num
  · have h9 : 0 < Real.sin u := h6 ▸ div_pos (lt_of_le_of_ne (not_lt.1 h8) h.symm) h7
    have h10 : u < Real.pi := by
      by_contra h11
      have h12 := Real.sin_nonneg_of_nonneg_of_le_pi (x := u - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h12
      linarith
    have h11 : ⌊u / Real.pi⌋ = 0 := by
      rw [Int.floor_eq_iff, le_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
      push_cast
      constructor <;> linarith
    rw [h11]
    norm_num

/-- The angle of the second entry. -/
theorem floor_second {ℓ m m' y : ℝ} (hℓ : 0 < ℓ) (h : y ^ 2 - ℓ * (1 - m' * y ^ 2) ≠ 0) :
    Real.sin ((frameLog 0 m 0).im - (frameLog ℓ m' y).im) ≠ 0 ∧
      ⌊((frameLog 0 m 0).im - (frameLog ℓ m' y).im) / Real.pi⌋ + 1 =
        if y ^ 2 - ℓ * (1 - m' * y ^ 2) < 0 then 1 else 0 := by
  have hr := Complex.slitPlane_ne_zero (turnedEntry_mem ℓ m' y)
  have hp := Complex.slitPlane_ne_zero (add_I_mem ℓ)
  obtain ⟨h1, h2⟩ := arg_add_I_mem hℓ
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_arg_turnedEntry_le ℓ m' y)
  have h5 : (frameLog 0 m 0).im - (frameLog ℓ m' y).im =
      -((ℓ + Complex.I : ℂ).arg + (turnedEntry ℓ m' y).arg) := by
    rw [im_frameLog, im_frameLog, turnedEntry_zero, Complex.arg_neg_I, Complex.ofReal_zero,
      zero_add, Complex.arg_I]
    ring
  have h6 : Real.sin (-((ℓ + Complex.I : ℂ).arg + (turnedEntry ℓ m' y).arg)) =
      -(y ^ 2 - ℓ * (1 - m' * y ^ 2)) / (‖turnedEntry ℓ m' y‖ * ‖(ℓ + Complex.I : ℂ)‖) := by
    have h7 : (ℓ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    rw [Real.sin_neg, Real.sin_add, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hr,
      Complex.cos_arg hp]
    simp [turnedEntry]
    field_simp
    ring
  have h7 : 0 < ‖turnedEntry ℓ m' y‖ * ‖(ℓ + Complex.I : ℂ)‖ :=
    mul_pos (norm_pos_iff.2 hr) (norm_pos_iff.2 hp)
  rw [h5, h6]
  refine ⟨div_ne_zero (neg_ne_zero.2 h) h7.ne', ?_⟩
  set u := -((ℓ + Complex.I : ℂ).arg + (turnedEntry ℓ m' y).arg) with hu
  split_ifs with h8
  · have h9 : 0 < Real.sin u := h6 ▸ div_pos (neg_pos.2 h8) h7
    have h10 : 0 < u := by
      by_contra h11
      exact h9.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h11) (by linarith))
    have h11 : ⌊u / Real.pi⌋ = 0 := by
      rw [Int.floor_eq_iff, le_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
      push_cast
      constructor <;> linarith
    rw [h11]
    norm_num
  · have h9 : Real.sin u < 0 := h6 ▸ div_neg_of_neg_of_pos
      (neg_neg_of_pos (lt_of_le_of_ne (not_lt.1 h8) h.symm)) h7
    have h10 : u < 0 := by
      by_contra h11
      exact h9.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 h11) (by linarith))
    have h11 : ⌊u / Real.pi⌋ = -1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
      push_cast
      constructor <;> linarith
    rw [h11]
    norm_num

end ScaledHalfPlane

end

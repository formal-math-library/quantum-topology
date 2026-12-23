/-
The zeros of Faddeev's quantum dilogarithm in the plane.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevInversion

/-!
# The zeros of the quantum dilogarithm

The continuation of `Complex.faddeevPhiC` is a finite product next to an exponential.  Its value is
`0` at the zeros of the function and, by default, at its poles, which are the negatives of the
zeros.

## Main results

* `FurtherNotions.faddeevPhiC_eq_zero_iff`: the points where the value is `0`.
-/

open Complex Finset

open scoped Real

namespace FurtherNotions

variable {b z : ℂ}

/-- For a point above the real line the value is `0` exactly at the poles. -/
theorem faddeevPhiC_eq_zero_iff_of_nonneg (hb : 0 < b.re) (hz : 0 ≤ z.im) :
    faddeevPhiC b z = 0 ↔ ∃ m n : ℕ, z = I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) := by
  obtain ⟨hp, hw, hs, -⟩ := AndersenKashaev.faddeevPeriod_spec hb
  set β := faddeevPeriod b with hβ
  have hβ' : β = b ∨ β = b⁻¹ := by
    rw [hβ, faddeevPeriod]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hβ0 : β ≠ 0 := ne_zero_of_re_pos hp
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hre : β.re ≤ β⁻¹.re := by linarith
  have him (j k : ℝ) : (I * ((j + 1 / 2) * β + (k + 1 / 2) * β⁻¹) : ℂ).im =
      (j + 1 / 2) * β.re + (k + 1 / 2) * β⁻¹.re := by
    rw [I_mul_im, add_re]
    have e1 : ((j : ℂ) + 1 / 2) * β = ((j + 1 / 2 : ℝ) : ℂ) * β := by push_cast; ring
    have e2 : ((k : ℂ) + 1 / 2) * β⁻¹ = ((k + 1 / 2 : ℝ) : ℂ) * β⁻¹ := by push_cast; ring
    rw [e1, e2, re_ofReal_mul, re_ofReal_mul]
  have hset : (∃ m n : ℕ, z = I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹)) ↔
      ∃ j k : ℕ, z = I * ((j + 1 / 2) * β + (k + 1 / 2) * β⁻¹) := by
    rcases hβ' with h | h
    · rw [h]
      exact exists₂_congr fun j k => by rw [show I / 2 * (b + b⁻¹) + j * (I * b) + k * (I * b⁻¹) =
        I * ((j + 1 / 2) * b + (k + 1 / 2) * b⁻¹) by ring]
    · rw [h, inv_inv, exists_comm]
      exact exists₂_congr fun j k => by rw [show I / 2 * (b + b⁻¹) + k * (I * b) + j * (I * b⁻¹) =
        I * ((j + 1 / 2) * b⁻¹ + (k + 1 / 2) * b) by ring]
  have hle : (⌊|z.im| / β.re⌋₊ : ℝ) * β.re ≤ z.im := by
    rw [abs_of_nonneg hz]
    exact (le_div_iff₀ hp).1 (Nat.floor_le (by positivity))
  rw [hset, faddeevPhiC]
  simp only [if_neg hb.le.not_gt, if_neg hb.not_ge, ← hβ, if_pos hz, div_eq_zero_iff, exp_ne_zero,
    false_or, prod_eq_zero_iff, mem_range]
  constructor
  · rintro ⟨j, hj, h0⟩
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (show exp
        (2 * π * β * (z - (j + 1 / 2) * β * I) - π * I) = 1 by
      rw [exp_sub, exp_pi_mul_I, div_neg, div_one]
      linear_combination -h0)
    have hzk : z = I * ((j + 1 / 2) * β + (k + 1 / 2) * β⁻¹) := by
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hβ0) ?_
      linear_combination hk + π * I * (2 * k + 1) * (mul_inv_cancel₀ hβ0).symm
    have hj1 : (j : ℝ) + 1 ≤ ⌊|z.im| / β.re⌋₊ := by exact_mod_cast hj
    have hk0 : 0 ≤ k := by
      have h3 : z.im = (j + 1 / 2) * β.re + (k + 1 / 2) * β⁻¹.re := by
        rw [hzk]
        exact_mod_cast him j k
      have h4 : 0 < (k + 1 / 2 : ℝ) * β⁻¹.re := by nlinarith
      have h5 : 0 < (k + 1 / 2 : ℝ) := pos_of_mul_pos_left h4 (AndersenKashaev.inv_re_pos hp).le
      have h6 : (-1 : ℝ) < k := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast h6
      omega
    lift k to ℕ using hk0
    exact ⟨j, k, by rw [hzk, Int.cast_natCast]⟩
  · rintro ⟨j, k, hjk⟩
    refine ⟨j, ?_, ?_⟩
    · rw [← Nat.succ_le_iff, Nat.le_floor_iff (by positivity), le_div_iff₀ hp, abs_of_nonneg hz,
        hjk]
      have := him j k
      push_cast at this ⊢
      rw [this]
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith [AndersenKashaev.inv_re_pos hp]
    · rw [hjk, show 2 * π * β * (I * ((j + 1 / 2) * β + (k + 1 / 2) * β⁻¹) - (j + 1 / 2) * β * I) =
        π * I + k * (2 * π * I) by
          linear_combination (2 * π * I * (k + 1 / 2)) * mul_inv_cancel₀ hβ0, exp_add,
        exp_pi_mul_I, exp_nat_mul_two_pi_mul_I]
      ring

/-- The poles and the zeros of the quantum dilogarithm. -/
theorem faddeevPhiC_eq_zero_iff (hb : 0 < b.re) : faddeevPhiC b z = 0 ↔
    (∃ m n : ℕ, z = I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹)) ∨
      ∃ m n : ℕ, -z = I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) := by
  have hneg (w : ℂ) : faddeevPhiC b w = 0 ↔ faddeevPhiC b (-w) = 0 := by
    rw [← inv_eq_zero, FurtherTheorems.StateIntegral.inv_faddeevPhiC hb, mul_eq_zero, inv_eq_zero]
    simp [exp_ne_zero]
  have hno {w : ℂ} (hw : w.im < 0) :
      ¬ ∃ m n : ℕ, w = I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) := by
    rintro ⟨m, n, h⟩
    have hb' := AndersenKashaev.inv_re_pos hb
    have h1 := congrArg im h
    rw [show I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) =
      I * (((m + 1 / 2 : ℝ) : ℂ) * b + ((n + 1 / 2 : ℝ) : ℂ) * b⁻¹) by push_cast; ring, I_mul_im,
      add_re, re_ofReal_mul, re_ofReal_mul] at h1
    have : 0 < (m + 1 / 2 : ℝ) * b.re + (n + 1 / 2 : ℝ) * b⁻¹.re := by positivity
    linarith
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [hneg, faddeevPhiC_eq_zero_iff_of_nonneg hb (by rw [neg_im]; linarith)]
    exact (or_iff_right (hno h)).symm
  · refine ⟨fun h0 => Or.inl ((faddeevPhiC_eq_zero_iff_of_nonneg hb h.ge).1 h0), ?_⟩
    rintro (h0 | h0)
    · exact (faddeevPhiC_eq_zero_iff_of_nonneg hb h.ge).2 h0
    · rw [hneg]
      exact (faddeevPhiC_eq_zero_iff_of_nonneg hb (by rw [neg_im]; linarith)).2 h0
  · rw [faddeevPhiC_eq_zero_iff_of_nonneg hb h.le]
    exact (or_iff_left (hno (by rw [neg_im]; linarith))).symm

end FurtherNotions

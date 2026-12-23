/-
The value of the cyclic dilogarithm at one.
-/
import Canon.StateIntegral.Dilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The cyclic dilogarithm at one

The number `D_N(1; ζ)` for `ζ = exp (2πi / N)` is not zero, and its argument is
`π (N - 1) (N - 2) / (12 N)`.

## Main results

* `Published2.CyclicDilogarithm.cyclicDilog_one_div_norm`: the number `D_N(1; ζ) / |D_N(1; ζ)|`.
-/

namespace Published2.CyclicDilogarithm

open Finset ZMod

variable {N : ℕ} [NeZero N]

/-- The number `1 - exp (2πi k / N)` in polar form. -/
theorem one_sub_stdAddChar {k : ℕ} (h0 : 0 < k) (hk : k < N) :
    1 - stdAddChar (1 : ZMod N) ^ k * 1 =
      Complex.exp (Real.log (2 * Real.sin (Real.pi * k / N)) +
        ((Real.pi * k / N - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h0.trans hk
  have h1 : (stdAddChar (1 : ZMod N) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / N) := by
    have := ZMod.stdAddChar_coe (N := N) 1
    simpa using this
  have hs : 0 < Real.sin (Real.pi * k / N) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk) Real.pi_pos
  rw [mul_one, h1, ← Complex.exp_nat_mul, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (by positivity)]
  set t : ℝ := Real.pi * k / N with ht
  have h2 : (k : ℂ) * (2 * Real.pi * Complex.I / N) = (2 * t : ℝ) * Complex.I := by
    rw [ht]; push_cast; ring
  rw [h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_two_mul, Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq t
  clear_value t
  generalize Real.cos t = c at *
  generalize Real.sin t = s at *
  apply Complex.ext
  · simp [pow_two]
    nlinarith
  · simp [pow_two]

/-- The cyclic dilogarithm at one, divided by its modulus, is
`exp (πi (N - 1) (N - 2) / (12 N))`. -/
theorem cyclicDilog_one_div_norm (N : ℕ) [NeZero N] :
    Complex.cyclicDilog N 1 (stdAddChar (1 : ZMod N)) /
        ‖Complex.cyclicDilog N 1 (stdAddChar (1 : ZMod N))‖ =
      Complex.exp ((Real.pi * (N - 1) * (N - 2) / (12 * N) : ℝ) * Complex.I) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let L : ℕ → ℂ := fun k => Real.log (2 * Real.sin (Real.pi * k / N)) +
        ((Real.pi * k / N - Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have h1 : Complex.cyclicDilog N 1 (stdAddChar (1 : ZMod N)) =
      Complex.exp (∑ k ∈ Ico 1 N, L k * ((k : ℂ) / N)) := by
    rw [Complex.exp_sum, Complex.cyclicDilog]
    refine prod_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hk' : Real.pi * k / N < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hk.2) Real.pi_pos
    have hk'' : 0 ≤ Real.pi * k / N := by positivity
    have him : (L k).im = Real.pi * k / N - Real.pi / 2 := by simp [L]
    rw [one_sub_stdAddChar (by omega) hk.2, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp]
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  have h2 : (∑ k ∈ Ico 1 N, L k * ((k : ℂ) / N)).im =
      Real.pi * (N - 1) * (N - 2) / (12 * N) := by
    have h3 : ∀ k : ℕ, (L k * ((k : ℂ) / N)).im =
        Real.pi / N ^ 2 * (k : ℝ) ^ 2 - Real.pi / (2 * N) * k := fun k => by
      have : (k : ℂ) / N = ((k / N : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_mul_ofReal]
      simp [L]
      field_simp
    rw [Complex.im_sum, sum_congr rfl fun k _ => h3 k, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have h4 : ∀ n : ℕ, ∑ k ∈ Ico 1 (n + 1), (k : ℝ) = n * (n + 1) / 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_Ico_succ_top (by omega), ih]; push_cast; ring
    have h5 : ∀ n : ℕ, ∑ k ∈ Ico 1 (n + 1), (k : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_Ico_succ_top (by omega), ih]; push_cast; ring
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
    rw [h4, h5]
    push_cast at hN ⊢
    field_simp
    ring
  rw [h1, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, ← h2]
  congr 1
  apply Complex.ext <;> simp

end Published2.CyclicDilogarithm

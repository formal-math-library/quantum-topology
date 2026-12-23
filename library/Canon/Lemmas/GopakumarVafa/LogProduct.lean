import Canon.Lemmas.GopakumarVafa.LogSinhc
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The logarithm of the `U(N)` product of the three-sphere
-/

namespace GopakumarVafa

open Real Finset

theorem two_mul_sum_range_sub (N : ℕ) :
    2 * ∑ j ∈ range N, ((N : ℝ) - j) = (N : ℝ) * (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have : ∀ j ∈ range n, ((n + 1 : ℕ) : ℝ) - j = ((n : ℝ) - j) + 1 := fun j _ => by
      push_cast; ring
    rw [sum_range_succ, sum_congr rfl this, sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    linarith

/-- Splits `log` of `(g / 2π) ^ (N / 2) ∏ (2 sinh (j g / 2)) ^ (N - j)` into the logarithm of
Barnes' `G (N + 1)`, elementary terms, and a sum of a smooth function on a mesh of width `1 / N`. -/
theorem log_sinh_product {N : ℕ} (hN : 1 ≤ N) {g : ℝ} (hg : 0 < g) :
    log ((g / (2 * π)) ^ ((N : ℝ) / 2) *
        ∏ j ∈ Ico 1 N, (2 * sinh ((j : ℝ) * g / 2)) ^ (N - j)) =
      (N : ℝ) ^ 2 / 2 * log g - (N : ℝ) / 2 * log (2 * π) +
        ∑ j ∈ range N, ((N : ℝ) - j) * log j +
        ∑ j ∈ range N, ((N : ℝ) - j) * logSinhc (j * g) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hs : ∀ j ∈ Ico 1 N, 0 < 2 * sinh ((j : ℝ) * g / 2) := fun j hj => by
    have : (0 : ℝ) < j := by exact_mod_cast (mem_Ico.1 hj).1
    have := sinh_pos_iff.2 (show (0 : ℝ) < j * g / 2 by positivity)
    positivity
  have hne : (g / (2 * π)) ^ ((N : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  rw [log_mul hne (prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hs j hj).ne'),
    log_rpow (by positivity), log_div hg.ne' h2π.ne',
    log_prod (fun j hj => pow_ne_zero _ (hs j hj).ne')]
  have hterm : ∀ j ∈ Ico 1 N, log ((2 * sinh ((j : ℝ) * g / 2)) ^ (N - j)) =
      ((N : ℝ) - j) * log g + (((N : ℝ) - j) * log j + ((N : ℝ) - j) * logSinhc (j * g)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast h1
    rw [log_pow, log_two_mul_sinh_half (mul_pos hj0 hg), log_mul hj0.ne' hg.ne',
      Nat.cast_sub h2.le]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← sum_mul]
  have e : ∀ f : ℕ → ℝ, ∑ j ∈ range N, f j = f 0 + ∑ j ∈ Ico 1 N, f j := fun f => by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  have h := two_mul_sum_range_sub N
  rw [e] at h
  rw [e fun j => ((N : ℝ) - j) * log j, e fun j => ((N : ℝ) - j) * logSinhc (j * g)]
  simp only [Nat.cast_zero, log_zero, mul_zero, zero_mul, logSinhc_zero, zero_add, sub_zero]
    at h ⊢
  have h' : ∑ j ∈ Ico 1 N, ((N : ℝ) - j) = ((N : ℝ) ^ 2 - N) / 2 := by linarith
  rw [h']
  ring

end GopakumarVafa

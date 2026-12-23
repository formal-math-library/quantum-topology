/-
The first descendant q-series of the figure-eight knot and its recurrence.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The series `G⁰` of the figure-eight knot

`G⁰ m = ∑ₙ (-1)ⁿ q^(n(n+1)/2 + m n) / (q; q)ₙ²` converges for `0 < |q| < 1` at every integer
`m`, and satisfies `G⁰ (m+1) - (2 - q^m) G⁰ m + G⁰ (m-1) = 0`.

## Main results

* `FigureEightDescendant.summable_term`: absolute convergence.
* `FigureEightDescendant.recurrence`: the linear recurrence.
-/

noncomputable section

open Filter

open scoped Topology

namespace FigureEightDescendant

/-- The summand `(-1)ⁿ q^(n(n+1)/2 + m n) / (q; q)ₙ²`. -/
def term (q : ℂ) (m : ℤ) (n : ℕ) : ℂ :=
  (-1) ^ n * q ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) /
    (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 2

/-- The series `G⁰ m`. -/
def gZero (q : ℂ) (m : ℤ) : ℂ := ∑' n, term q m n

variable {q : ℂ}

/-- In the unit disc no factor of a finite product vanishes. -/
theorem one_sub_pow_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : 1 - q ^ (n + 1) ≠ 0 := fun h => by
  have := congrArg (‖·‖) (sub_eq_zero.1 h)
  simp only [norm_one, norm_pow] at this
  exact (pow_lt_one₀ (norm_nonneg q) hq n.succ_ne_zero).ne' this

/-- Consecutive summands differ by `-q^(n+1+m) / (1 - q^(n+1))²`. -/
theorem term_succ (hq : q ≠ 0) (m : ℤ) (n : ℕ) :
    term q m (n + 1) = -(q ^ ((n : ℤ) + 1 + m)) / (1 - q ^ (n + 1)) ^ 2 * term q m n := by
  have h : ((((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) + m * ((n + 1 : ℕ) : ℤ)) =
      ((n : ℤ) + 1 + m) + (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) := by
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    push_cast
    ring
  simp only [term, h, zpow_add₀ hq, Finset.prod_range_succ, mul_pow, pow_succ (-1 : ℂ) n]
  rw [div_mul_div_comm, mul_comm ((1 - q ^ (n + 1)) ^ 2)]
  congr 1
  ring

/-- The series converges absolutely in the punctured unit disc. -/
theorem summable_term (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    Summable fun n => ‖term q m n‖ := by
  have h1 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq'
  have h2 : Tendsto (fun n : ℕ => -(q ^ n * q ^ (1 + m)) / (1 - q ^ n * q) ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (1 - q ^ n * q) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (h1.mul_const q) |>.pow 2
    have h4 := (h1.mul_const (q ^ (1 + m))).neg.div h3 one_ne_zero
    rw [zero_mul, neg_zero, zero_div] at h4
    exact h4
  have h := (tendsto_norm_zero.comp h2).eventually (ge_mem_nhds (one_half_pos (α := ℝ)))
  refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
  filter_upwards [h] with n hn
  simp only [norm_norm, term_succ hq m n, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans (le_of_eq ?_) hn
  simp only [Function.comp_apply, pow_succ]
  rw [show (n : ℤ) + 1 + m = n + (1 + m) by ring, zpow_add₀ hq, zpow_natCast]

/-- The summands at `m + 1` and `m - 1` differ from those at `m` by powers of `qⁿ`. -/
theorem term_shift (hq : q ≠ 0) (m l : ℤ) (n : ℕ) :
    term q (m + l) n = q ^ (l * n) * term q m n := by
  simp only [term]
  rw [show (((n * (n + 1) / 2 : ℕ) : ℤ) + (m + l) * n) =
    l * n + (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) by ring, zpow_add₀ hq]
  ring

/-- The recurrence of the series: `G⁰ (m+1) - (2 - q^m) G⁰ m + G⁰ (m-1) = 0`. -/
theorem recurrence (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    gZero q (m + 1) - (2 - q ^ m) * gZero q m + gZero q (m - 1) = 0 := by
  have s : ∀ k, Summable (term q k) := fun k => (summable_term hq hq' k).of_norm
  set u : ℕ → ℂ := fun n => term q (m + 1) n + term q (m - 1) n - 2 * term q m n with hu
  have su : Summable u := ((s _).add (s _)).sub ((s m).mul_left 2)
  have key : ∀ n, u (n + 1) = -(q ^ m) * term q m n := by
    intro n
    have hd := one_sub_pow_ne_zero hq' n
    have hp : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq
    simp only [hu, sub_eq_add_neg m 1, term_shift hq m _ (n + 1), one_mul,
      zpow_natCast, neg_mul, zpow_neg, term_succ hq m n]
    rw [show (n : ℤ) + 1 + m = ((n + 1 : ℕ) : ℤ) + m by push_cast; ring, zpow_add₀ hq,
      zpow_natCast]
    field_simp
    ring
  have h0 : u 0 = 0 := by simp [hu, term]; norm_num
  have e : ∑' n, u n = -(q ^ m) * gZero q m := by
    rw [su.tsum_eq_zero_add, h0, zero_add, gZero, ← tsum_mul_left]
    exact tsum_congr key
  have e' : ∑' n, u n = gZero q (m + 1) + gZero q (m - 1) - 2 * gZero q m := by
    rw [((s _).add (s _)).tsum_sub ((s m).mul_left 2), (s _).tsum_add (s _), tsum_mul_left]
    rfl
  linear_combination e - e'

end FigureEightDescendant

end

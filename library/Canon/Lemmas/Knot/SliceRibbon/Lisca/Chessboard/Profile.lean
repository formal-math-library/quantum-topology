/-
The height profile of the surface swept through the plat of a continued fraction.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The height profile

A surface is to be swept upwards through a four-strand plat with twist regions at the heights
between consecutive integers `0, …, n`.  Between the regions it passes a saddle at each of these
integers, and in the middle of a region it consists of two flat strips.  The profile
`Knot.SliceRibbon.Lisca.Chessboard.pattern n` records this: it takes the values `± 1` alternately
in the middles of the intervals and crosses zero at the saddles, linearly near each of them.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.pattern_eq_zero_iff`: the zeros are the saddles.
* `Knot.SliceRibbon.Lisca.Chessboard.hasDerivAt_pattern`: they are simple.
* `Knot.SliceRibbon.Lisca.Chessboard.pattern_interval`: the profile on the interval between two
  saddles.
-/

open scoped ContDiff Topology
open Set Filter Real Finset

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

/-- A cut-off that is one on `|v| ≤ 1/16` and zero on `1/4 ≤ |v|`. -/
def stepCutoff (v : ℝ) : ℝ := smoothTransition ((1 / 16 - v ^ 2) / (1 / 16 - 1 / 256))

theorem stepCutoff_nonneg (v : ℝ) : 0 ≤ stepCutoff v := smoothTransition.nonneg _

theorem stepCutoff_le_one (v : ℝ) : stepCutoff v ≤ 1 := smoothTransition.le_one _

theorem stepCutoff_neg (v : ℝ) : stepCutoff (-v) = stepCutoff v := by simp [stepCutoff]

theorem contDiff_stepCutoff : ContDiff ℝ ∞ stepCutoff :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem stepCutoff_of_abs_le {v : ℝ} (h : |v| ≤ 1 / 16) : stepCutoff v = 1 :=
  smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs v, abs_nonneg v])

theorem stepCutoff_of_le_abs {v : ℝ} (h : 1 / 4 ≤ |v|) : stepCutoff v = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs v, abs_nonneg v]) (by norm_num))

/-- The quotient of the step by its argument. -/
def stepSlope (v : ℝ) : ℝ := 4 * stepCutoff v + (1 - stepCutoff v) / |v|

theorem stepSlope_neg (v : ℝ) : stepSlope (-v) = stepSlope v := by
  simp [stepSlope, stepCutoff_neg]

theorem stepSlope_of_abs_le {v : ℝ} (h : |v| ≤ 1 / 16) : stepSlope v = 4 := by
  simp [stepSlope, stepCutoff_of_abs_le h]

theorem stepSlope_pos (v : ℝ) : 0 < stepSlope v := by
  rcases le_or_gt (|v|) (1 / 16) with h | h
  · rw [stepSlope_of_abs_le h]
    norm_num
  have hv : 0 < |v| := by linarith
  rcases (stepCutoff_le_one v).eq_or_lt with e | e
  · simp [stepSlope, e]
  · have := stepCutoff_nonneg v
    have : 0 < (1 - stepCutoff v) / |v| := div_pos (by linarith) hv
    unfold stepSlope
    linarith

theorem contDiff_stepSlope : ContDiff ℝ ∞ stepSlope := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    refine (contDiffAt_const (c := (4 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 16 by norm_num)] with w hw
    exact stepSlope_of_abs_le (by simpa [Real.dist_eq] using (Metric.mem_ball.1 hw).le)
  · exact (contDiffAt_const.mul contDiff_stepCutoff.contDiffAt).add
      ((contDiffAt_const.sub contDiff_stepCutoff.contDiffAt).div (contDiffAt_abs hv)
        (abs_ne_zero.2 hv))

/-- A smooth odd step from `-1` to `1`, linear near zero and constant for `1/4 ≤ |v|`. -/
def step (v : ℝ) : ℝ := v * stepSlope v

theorem step_neg (v : ℝ) : step (-v) = -step v := by simp [step, stepSlope_neg]

theorem contDiff_step : ContDiff ℝ ∞ step := contDiff_id.mul contDiff_stepSlope

theorem step_eq_zero_iff {v : ℝ} : step v = 0 ↔ v = 0 := by
  simp [step, (stepSlope_pos v).ne']

theorem step_of_abs_le {v : ℝ} (h : |v| ≤ 1 / 16) : step v = 4 * v := by
  rw [step, stepSlope_of_abs_le h, mul_comm]

theorem step_of_ge {v : ℝ} (h : 1 / 4 ≤ v) : step v = 1 := by
  have hv : 0 < v := by linarith
  simp [step, stepSlope, stepCutoff_of_le_abs (h.trans (le_abs_self v)), abs_of_pos hv,
    hv.ne']

theorem step_of_le {v : ℝ} (h : v ≤ -(1 / 4)) : step v = -1 := by
  have := step_of_ge (show 1 / 4 ≤ -v by linarith)
  rw [step_neg] at this
  linarith

theorem abs_step_le_one (v : ℝ) : |step v| ≤ 1 := by
  wlog hv : 0 ≤ v generalizing v
  · simpa [step_neg] using this (-v) (by linarith)
  rcases le_or_gt (1 / 4) v with h | h
  · simp [step_of_ge h]
  rw [step, stepSlope, abs_of_nonneg hv, mul_add, abs_of_nonneg]
  · rcases hv.eq_or_lt with rfl | hv'
    · simp
    rw [mul_div_cancel₀ _ hv'.ne']
    nlinarith [stepCutoff_nonneg v, stepCutoff_le_one v]
  · have := stepCutoff_nonneg v
    have : 0 ≤ 1 - stepCutoff v := sub_nonneg.2 (stepCutoff_le_one v)
    positivity

/-- The height profile with saddles at `0, …, n`, equal to `-1` above the last one. -/
def pattern (n : ℕ) (u : ℝ) : ℝ := -∏ k ∈ range (n + 1), step (u - k)

theorem contDiff_pattern (n : ℕ) : ContDiff ℝ ∞ (pattern n) :=
  (contDiff_prod fun _ _ => contDiff_step.comp (contDiff_id.sub contDiff_const)).neg

theorem abs_pattern_le_one (n : ℕ) (u : ℝ) : |pattern n u| ≤ 1 := by
  rw [pattern, abs_neg, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => abs_step_le_one _

theorem pattern_mem_Icc (n : ℕ) (u : ℝ) : pattern n u ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_pattern_le_one n u)

theorem pattern_eq_zero_iff {n : ℕ} {u : ℝ} : pattern n u = 0 ↔ ∃ k ≤ n, u = k := by
  simp [pattern, prod_eq_zero_iff, step_eq_zero_iff, sub_eq_zero]

theorem prod_step_of_ge {n : ℕ} {u : ℝ} (h : ∀ k ≤ n, (k : ℝ) + 1 / 4 ≤ u) :
    ∏ k ∈ range (n + 1), step (u - k) = 1 :=
  prod_eq_one fun k hk => step_of_ge (by linarith [h k (Nat.lt_succ_iff.1 (mem_range.1 hk))])

theorem pattern_of_ge {n : ℕ} {u : ℝ} (h : (n : ℝ) + 1 / 4 ≤ u) : pattern n u = -1 := by
  rw [pattern, prod_step_of_ge fun k hk => ?_]
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith

theorem pattern_of_le {n : ℕ} {u : ℝ} (h : u ≤ -(1 / 4)) : pattern n u = (-1) ^ n := by
  rw [pattern, prod_eq_pow_card (b := (-1 : ℝ)) fun k _ => step_of_le (by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), card_range, pow_succ]
  ring

/-- The profile near the saddle `i`. -/
theorem pattern_near {n i : ℕ} (hi : i ≤ n) {u : ℝ} (hu : |u - i| ≤ 3 / 4) :
    pattern n u = -(-1) ^ (n - i) * step (u - i) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [pattern]
  | succ n ih =>
    rcases Nat.lt_or_ge n i with h | h
    · obtain rfl : i = n + 1 := by omega
      rw [pattern, prod_range_succ, prod_step_of_ge fun k hk => ?_]
      · simp
      · have : (k : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at h1
        linarith
    · have hn : step (u - ↑(n + 1)) = -1 := step_of_le (by
        have : (i : ℝ) ≤ n := by exact_mod_cast h
        push_cast
        linarith)
      have e := ih h
      rw [pattern] at e ⊢
      rw [prod_range_succ, hn, Nat.succ_sub h, pow_succ]
      linear_combination -e

/-- The zeros of the profile are simple. -/
theorem hasDerivAt_pattern {n i : ℕ} (hi : i ≤ n) :
    HasDerivAt (pattern n) (-(-1) ^ (n - i) * 4) (i : ℝ) := by
  have h : HasDerivAt (fun u : ℝ => -(-1) ^ (n - i) * (4 * (u - i))) (-(-1) ^ (n - i) * 4)
      (i : ℝ) := by
    simpa using (((hasDerivAt_id (i : ℝ)).sub_const (i : ℝ)).const_mul (4 : ℝ)).const_mul
      (-(-1 : ℝ) ^ (n - i))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (i : ℝ) (show (0 : ℝ) < 1 / 16 by norm_num)] with w hw
  have hw' : |w - i| ≤ 1 / 16 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hw).le
  rw [pattern_near hi (by linarith), step_of_abs_le hw']

/-- The profile between the saddles `i` and `i + 1`. -/
theorem pattern_interval {n i : ℕ} (hi : i < n) {u : ℝ} (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) :
    pattern n u = -(-1) ^ (n - i) * (step (u - i) * step (i + 1 - u)) := by
  rcases le_total (u - i) (3 / 4) with h | h
  · rw [pattern_near hi.le (abs_le.2 ⟨by linarith [hu.1], h⟩),
      step_of_ge (v := (i : ℝ) + 1 - u) (by linarith), mul_one]
  · rw [pattern_near (i := i + 1) hi (abs_le.2 ?_), step_of_ge (v := u - i) (by linarith), one_mul,
      show n - i = n - (i + 1) + 1 by omega, pow_succ,
      show (i : ℝ) + 1 - u = -(u - ((i + 1 : ℕ) : ℝ)) by push_cast; ring, step_neg]
    · ring
    · push_cast
      constructor <;> linarith [hu.2]

/-- The profile in the middle between two saddles. -/
theorem pattern_middle {n i : ℕ} (hi : i < n) {u : ℝ}
    (hu : u ∈ Set.Icc ((i : ℝ) + 1 / 4) (i + 3 / 4)) : pattern n u = -(-1) ^ (n - i) := by
  rw [pattern_interval hi ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    step_of_ge (by linarith [hu.1]), step_of_ge (by linarith [hu.2]), one_mul, mul_one]

end Knot.SliceRibbon.Lisca.Chessboard

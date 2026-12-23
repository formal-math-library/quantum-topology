/-
The power sums of the figure-eight knot against expansions in half-integral powers.
-/
import Canon.Lemmas.FurtherProofs.Proofs.ExpansionGrowth
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# No expansion in half-integral powers

The sums of the sixteenth and of the thirty-second powers of the coloured Jones values of the
figure-eight knot differ in growth by a cube root of the level.  So they do not both have an
expansion in half-integral powers of the level and powers of its logarithm.

## Main results

* `FurtherProofs.FigureEight.false_of_hasExpansion`: the contradiction.
-/

open Filter Asymptotics Finset FurtherProofs.ExpansionGrowth

namespace FurtherProofs.FigureEight

/-- The even power sums are not smaller than a power of the level. -/
theorem sq_le_powerSum {p r : ℕ} (hp : Even p) (hr : 2 ≤ r) : (2 / r : ℝ) ^ 2 ≤ powerSum p r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (2 / r : ℝ) ≤ Real.sin (Real.pi * (1 : ℕ) / r) := by
    have h := Real.mul_le_sin (x := Real.pi * (1 : ℕ) / r) (by positivity) (by
      rw [Nat.cast_one, mul_one]
      exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos hr')
    refine le_trans (le_of_eq ?_) h
    field_simp
    simp
  have h2 := single_le_sum (s := range r)
    (f := fun l : ℕ => Real.sin (Real.pi * l / r) ^ 2 * jonesValue r l ^ p)
    (fun l _ => mul_nonneg (sq_nonneg _) (hp.pow_nonneg _)) (mem_range.2 (show 1 < r by omega))
  refine le_trans ?_ h2
  simp only [jonesValue, range_one, sum_singleton, range_zero, prod_empty, one_pow, mul_one]
  gcongr

/-- **No expansion in half-integral powers.** If the square of the sum of the sixteenth powers is
comparable with the sum of the thirty-second powers times the cube root of the level, the two sums
do not both have expansions in half-integral powers of the level. -/
theorem false_of_hasExpansion
    (h : (fun n : ℕ => powerSum 16 (6 * n) ^ 2) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * powerSum 32 (6 * n))
    {h₁ h₂ : ℕ} {f g : ℕ → ℂ} (hf : HasExpansion h₁ f) (hg : HasExpansion h₂ g)
    (hf' : ∀ r : ℕ, 2 ≤ r → ‖f r‖ = 2 / r * powerSum 16 r)
    (hg' : ∀ r : ℕ, 2 ≤ r → ‖g r‖ = 2 / r * powerSum 32 r) : False := by
  have hlow : ∀ {p : ℕ} {f : ℕ → ℂ}, Even p → (∀ r : ℕ, 2 ≤ r → ‖f r‖ = 2 / r * powerSum p r) →
      (fun n : ℕ => ((6 * n : ℕ) : ℝ) ^ (-3 : ℝ)) =O[atTop] fun n => f (6 * n) := by
    intro p f hp hf
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hr : 2 ≤ 6 * n := by omega
    have hr' : (0 : ℝ) < (6 * n : ℕ) := by positivity
    rw [hf _ hr, one_mul, Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sq_le_powerSum hp hr) (by positivity))
    rw [Real.rpow_neg hr'.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      ← one_div, ← pow_succ', div_pow]
    gcongr
    norm_num
  have hfg : (fun n : ℕ => ‖f (6 * n)‖ ^ 2) =Θ[atTop]
      fun n : ℕ => ((6 * n : ℕ) : ℝ) ^ (-2 / 3 : ℝ) * ‖g (6 * n)‖ := by
    have e1 : (fun n : ℕ => ‖f (6 * n)‖ ^ 2) =ᶠ[atTop]
        fun n : ℕ => (2 / (6 * n : ℕ) : ℝ) ^ 2 * powerSum 16 (6 * n) ^ 2 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hf' _ (by omega), mul_pow]
    have e2 : (fun n : ℕ => (2 / (6 * n : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) ^ (1 / 3 : ℝ) * powerSum 32 (6 * n))) =ᶠ[atTop] fun n : ℕ =>
          2 * (6 : ℝ) ^ (-1 / 3 : ℝ) * (((6 * n : ℕ) : ℝ) ^ (-2 / 3 : ℝ) * ‖g (6 * n)‖) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h6 : (6 : ℝ) ^ (-1 / 3 : ℝ) * (6 : ℝ) ^ (-2 / 3 : ℝ) = 6⁻¹ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_neg_one]
        norm_num
      have h1 : (n : ℝ) ^ (1 / 3 : ℝ) = n * (n : ℝ) ^ (-2 / 3 : ℝ) := by
        rw [← Real.rpow_one_add' hn'.le (by norm_num)]
        norm_num
      rw [hg' _ (by omega), h1]
      push_cast
      rw [Real.mul_rpow (by norm_num) hn'.le]
      generalize (6 : ℝ) ^ (-1 / 3 : ℝ) = a at h6 ⊢
      generalize (6 : ℝ) ^ (-2 / 3 : ℝ) = b at h6 ⊢
      generalize (n : ℝ) ^ (-2 / 3 : ℝ) = x
      rw [show 2 * a * (b * x * (2 / (6 * n) * powerSum 32 (6 * n))) =
        a * b * (2 * x * (2 / (6 * n) * powerSum 32 (6 * n))) by ring, h6]
      field_simp
    exact (isTheta_const_mul_right (by positivity)).1
      (e1.trans_isTheta (((isTheta_refl _ _).mul h).trans_eventuallyEq e2))
  obtain ⟨k, hk⟩ := hf.exists_eq_half hg (q := 6) (by norm_num)
    (hlow (by decide) hf') (hlow (by decide) hg') hfg
  have h1 : (3 * k : ℝ) = -4 := by linarith
  norm_cast at h1
  omega

end FurtherProofs.FigureEight

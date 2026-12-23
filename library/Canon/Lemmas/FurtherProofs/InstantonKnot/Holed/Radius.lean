/-
The radius of the circles about a hole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Surface

/-!
# The radius of the circles about a hole

## Main results

* `FurtherProofs.InstantonKnot.strictAnti_holeRadius`,
  `FurtherProofs.InstantonKnot.exists_holeRadius_eq`: every positive number is the logarithm of
  the radius at exactly one time.
* `FurtherProofs.InstantonKnot.holeRadius_one_div_sub_one`: the time `1 / t - 1`.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem holeRadius_pos (t : ℝ) : 0 < holeRadius t :=
  sub_pos.2 (Real.lt_sqrt_of_sq_lt (lt_add_one _))

theorem contDiff_holeRadius : ContDiff ℝ ∞ holeRadius :=
  (ContDiff.sqrt (by fun_prop) fun t => by positivity).sub (by fun_prop)

theorem deriv_holeRadius_neg (t : ℝ) : deriv holeRadius t < 0 := by
  have h0 : (1 + t) ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := (((h1.fun_pow 2).add_const 1).sqrt h0).sub h1
  have h3 : 0 < √((1 + t) ^ 2 + 1) := by positivity
  refine (HasDerivAt.deriv (f := holeRadius) h2).trans_lt (sub_neg.2 ?_)
  have h4 : 1 + t < √((1 + t) ^ 2 + 1) := sub_pos.1 (holeRadius_pos t)
  refine (div_lt_one (by positivity)).2 ?_
  simpa using h4

theorem strictAnti_holeRadius : StrictAnti holeRadius :=
  strictAnti_of_deriv_neg deriv_holeRadius_neg

theorem exists_holeRadius_eq {v : ℝ} (hv : 0 < v) : ∃ t, holeRadius t = v := by
  refine ⟨(v⁻¹ - v) / 2 - 1, ?_⟩
  have h : (1 + ((v⁻¹ - v) / 2 - 1)) ^ 2 + 1 = ((v⁻¹ + v) / 2) ^ 2 := by field_simp; ring
  rw [holeRadius, h, Real.sqrt_sq (by positivity)]
  ring

theorem holeRadius_one_div_sub_one {t : ℝ} (ht : 0 < t) :
    holeRadius (1 / t - 1) = t / (1 + √(1 + t ^ 2)) := by
  have h1 : (1 + (1 / t - 1)) ^ 2 + 1 = (1 + t ^ 2) / t ^ 2 := by field_simp; ring
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)
  rw [holeRadius, h1, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  field_simp
  linear_combination h2

/-- The radius on both sides of a circle between two surfaces with a hole. -/
theorem contDiff_neckRadius : ContDiff ℝ ∞ fun t : ℝ => t / (1 + √(1 + t ^ 2)) :=
  contDiff_id.div (contDiff_const.add (ContDiff.sqrt (by fun_prop) fun t => by positivity))
    fun t => by positivity

theorem hasDerivAt_neckRadius : HasDerivAt (fun t : ℝ => t / (1 + √(1 + t ^ 2))) (1 / 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + √(1 + t ^ 2)) _ 0 :=
    ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1).sqrt (by simp)).const_add 1
  exact ((hasDerivAt_id (0 : ℝ)).fun_div h1 (by simp)).congr_deriv (by norm_num)

theorem holeRadius_lt_three {t : ℝ} (ht : -2 ≤ t) : holeRadius t < 3 := by
  refine (strictAnti_holeRadius.antitone ht).trans_lt (sub_lt_iff_lt_add.2 ?_)
  exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

end FurtherProofs.InstantonKnot

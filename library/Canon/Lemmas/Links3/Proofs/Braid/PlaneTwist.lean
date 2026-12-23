import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatTwistWord
import Canon.Published3.Knot.DiffeomorphismPlat

/-!
# Half twists of the plane and their products

The proofs about two-bridge links use half twists of the plane `ℝ × ℝ` and their products for a
continued fraction. They are the official ones for one profile.

## Main definitions

* `Published3.Links.PlaneTwist.profile`: the profile.

## Main results

* `Published3.Links.PlaneTwist.planeTwist_eq`: the half twists.
* `Published3.Links.PlaneTwist.twistWord_eq`: the products of a continued fraction, up to a quarter
  turn that comes first.
-/

open Canon.PlatModel Complex
open scoped ContDiff

namespace Published3.Links.PlaneTwist

private theorem twistCutoff_eq_one {s : ℝ} (h : s ≤ 5 / 4) : twistCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The profile of the half twists of the proofs: the angle falls between the distances `√(5/4)` and
`√2`. -/
noncomputable def profile : TwistProfile where
  toFun t := if t ≤ 1 then 1 else twistCutoff (t ^ 2)
  inner := 1
  outer := √2
  inner_pos := one_pos
  contDiff := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain h | h := lt_or_ge t (11 / 10)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s (hs : s < 11 / 10)
      split_ifs with h1
      · rfl
      · exact twistCutoff_eq_one (by nlinarith)
    · have h2 : ContDiff ℝ ∞ fun t : ℝ => twistCutoff (t ^ 2) :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
      refine h2.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show 1 < t by linarith)] with s (hs : 1 < s)
      exact if_neg hs.not_ge
  eq_one _ ht := if_pos ht
  eq_zero t ht := by
    have h1 : 1 < t := (Real.lt_sqrt one_pos.le).2 (by norm_num) |>.trans_le ht
    have h : 2 ≤ t ^ 2 := (Real.sqrt_le_left (by linarith)).1 ht
    rw [if_neg h1.not_ge]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The part of the angle by which the circle of radius `t` is turned. -/
theorem profile_apply {t : ℝ} (ht : 0 ≤ t) : profile t = twistCutoff (t ^ 2) := by
  change (if t ≤ 1 then 1 else twistCutoff (t ^ 2)) = _
  split_ifs with h
  · exact (twistCutoff_eq_one (by nlinarith)).symm
  · rfl

/-- **The half twists of the proofs are the official ones.** -/
theorem planeTwist_eq (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) :
    equivRealProd.symm (Canon.PlatModel.planeTwist c k p) =
      smoothHalfTwist profile (equivRealProd.symm c) k (equivRealProd.symm p) := by
  have h : profile ‖equivRealProd.symm p - equivRealProd.symm c‖ =
      twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) := by
    rw [profile_apply (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    simp
  change _ = _ + cexp _ * _
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [add_re, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    rfl
  · rw [add_im, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, add_comm (Real.cos _ * _)]
    rfl

/-- **The products of half twists for a continued fraction are the official ones**, after a first
map that is the identity or a quarter turn. The half twists are those about the points `(0, -1)` and
`(1, 0)`. The words of `h = false` begin with the second kind of half twists and belong to the
continued fractions whose first entry is zero. -/
theorem twistWord_eq (h : Bool) (l : List ℤ) (p : ℝ × ℝ) :
    equivRealProd.symm (twistWord h l p) = rationalTwist profile (-I) 1 (if h then l else 0 :: l)
      (equivRealProd.symm (baseTurn (wordBase h l) p)) := by
  have h0 (c z : ℂ) : smoothHalfTwist profile c (-0) z = z := by
    change profile.rotate c _ z = z
    rw [neg_zero, Int.cast_zero, zero_mul, profile.rotate_zero]
  have hI : equivRealProd.symm (0, -1) = -I := Complex.ext (by simp) (by simp)
  have h1 : equivRealProd.symm (1, 0) = 1 := Complex.ext (by simp) (by simp)
  induction l generalizing h with
  | nil =>
    cases h
    · exact (h0 _ _).symm
    · rfl
  | cons a l ih =>
    cases h
    · refine (planeTwist_eq (1, 0) a (twistWord true l p)).trans (Eq.trans ?_ (h0 _ _).symm)
      rw [ih true, h1]
      rfl
    · refine (planeTwist_eq (0, -1) (-a) (twistWord false l p)).trans ?_
      rw [ih false, hI]
      cases l <;> exact congrArg _ (h0 _ _)

end Published3.Links.PlaneTwist

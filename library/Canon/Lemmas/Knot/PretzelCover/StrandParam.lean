/-
A regular parameter along the strands of the branch set of a pretzel cover.
-/
import Canon.Lemmas.Knot.PretzelCover.Band
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A regular parameter along the strands

A strand of a band meets the two circles at `a = ± 1`, where `a` is flat as a function of the
longitude.  Here `a = strandParam u` for the longitude offset `u` near the ends, `a = 3 u / 2` in
the middle where all the twisting is done, and the function is smooth and strictly increasing.

## Main definitions

* `Knot.PretzelCover.strandParam`: the parameter `a` as a function of `u`.
* `Knot.PretzelCover.halfHeight`: the imaginary part of a strand in its disc.

## Main results

* `Knot.PretzelCover.deriv_strandParam_pos`
* `Knot.PretzelCover.strandRadius_strandParam`
* `Knot.PretzelCover.deriv_twistShare_neg`
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot.PretzelCover

/-- The parameter of a strand near its upper end, `u` being the distance from the middle. -/
def flatEnd (u : ℝ) : ℝ := √(1 - exp 1 * expNegInvGlue (2 * (1 - 2 * u)))

/-- The cutoff between the middle and the ends. -/
def endShare (u : ℝ) : ℝ := smoothTransition (16 * u - 6)

/-- The parameter on the upper half of a strand. -/
def upperParam (u : ℝ) : ℝ := (1 - endShare u) * (3 / 2 * u) + endShare u * flatEnd u

/-- The parameter `a` of a strand at the offset `u`: odd, linear in the middle, flat at the ends. -/
def strandParam (u : ℝ) : ℝ := if u < 0 then -upperParam (-u) else upperParam u

/-- The imaginary part, for `ε = 1`, of a strand with `p` half twists in its disc. -/
def halfHeight (p : ℤ) (a : ℝ) : ℝ := strandRadius a * sin (p * π * twistShare a) / 2

theorem glue_lt {u : ℝ} (hu : 1 / 4 < u) : exp 1 * expNegInvGlue (2 * (1 - 2 * u)) < 1 := by
  rcases le_or_gt (2 * (1 - 2 * u)) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    norm_num
  · rw [expNegInvGlue, if_neg h.not_ge, ← exp_add, exp_lt_one_iff]
    have : 1 < (2 * (1 - 2 * u))⁻¹ := (one_lt_inv₀ h).2 (by linarith)
    linarith

theorem contDiffAt_flatEnd {u : ℝ} (hu : 1 / 4 < u) : ContDiffAt ℝ ∞ flatEnd u :=
  ContDiffAt.sqrt (contDiffAt_const.sub (contDiffAt_const.mul
    ((expNegInvGlue.contDiff.comp (by fun_prop)).contDiffAt))) (by linarith [glue_lt hu])

theorem contDiff_endShare : ContDiff ℝ ∞ endShare :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem endShare_of_le {u : ℝ} (hu : u ≤ 3 / 8) : endShare u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem endShare_of_ge {u : ℝ} (hu : 7 / 16 ≤ u) : endShare u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem upperParam_of_le {u : ℝ} (hu : u ≤ 3 / 8) : upperParam u = 3 / 2 * u := by
  simp [upperParam, endShare_of_le hu]

theorem upperParam_of_ge {u : ℝ} (hu : 7 / 16 ≤ u) : upperParam u = flatEnd u := by
  simp [upperParam, endShare_of_ge hu]

theorem strandParam_of_abs_le {u : ℝ} (hu : |u| ≤ 3 / 8) : strandParam u = 3 / 2 * u := by
  rw [abs_le] at hu
  unfold strandParam
  split_ifs
  · rw [upperParam_of_le (by linarith)]
    ring
  · rw [upperParam_of_le (by linarith)]

theorem strandParam_of_nonneg {u : ℝ} (hu : 0 ≤ u) : strandParam u = upperParam u :=
  if_neg hu.not_gt

theorem strandParam_neg (u : ℝ) : strandParam (-u) = -strandParam u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [strandParam_of_nonneg (by linarith), strandParam, if_pos h, neg_neg]
  · simp [strandParam, upperParam, endShare_of_le (show (0 : ℝ) ≤ 3 / 8 by norm_num)]
  · rw [strandParam_of_nonneg h.le, strandParam, if_pos (by linarith), neg_neg]

theorem contDiff_strandParam : ContDiff ℝ ∞ strandParam := by
  have hup : ∀ u : ℝ, 1 / 4 < u → ContDiffAt ℝ ∞ upperParam u := fun u hu =>
    ((contDiffAt_const.sub contDiff_endShare.contDiffAt).mul
      (contDiffAt_const.mul contDiffAt_id)).add
      (contDiff_endShare.contDiffAt.mul (contDiffAt_flatEnd hu))
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge |u| (3 / 8) with h | h
  · refine ((contDiff_const.mul contDiff_id).contDiffAt (x := u) (n := ∞)).congr_of_eventuallyEq
      (f := fun v : ℝ => 3 / 2 * v) ?_
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h] with v hv
    exact strandParam_of_abs_le hv.le
  · rcases le_abs.1 h with h | h
    · refine (hup u (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show 0 < u by linarith)] with v hv
      exact strandParam_of_nonneg (le_of_lt hv)
    · refine (((hup (-u) (by linarith)).comp u contDiffAt_id.neg).neg).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show u < 0 by linarith)] with v hv
      exact if_pos hv

theorem sq_flatEnd {u : ℝ} (hu : 1 / 4 < u) :
    flatEnd u ^ 2 = 1 - exp 1 * expNegInvGlue (2 * (1 - 2 * u)) :=
  sq_sqrt (by linarith [glue_lt hu])

theorem strandParam_of_ge_half {u : ℝ} (hu : 1 / 2 ≤ u) : strandParam u = 1 := by
  rw [strandParam_of_nonneg (by linarith), upperParam_of_ge (by linarith), flatEnd,
    expNegInvGlue.zero_of_nonpos (by linarith)]
  simp

theorem strandParam_of_le_neg_half {u : ℝ} (hu : u ≤ -(1 / 2)) : strandParam u = -1 := by
  rw [← neg_neg u, strandParam_neg, strandParam_of_ge_half (by linarith)]

/-- The end part is above the middle part on the interval where they are mixed. -/
theorem lt_flatEnd {u : ℝ} (h₀ : 3 / 8 ≤ u) (h₁ : u ≤ 7 / 16) : 3 / 2 * u < flatEnd u := by
  have hx : 0 < 2 * (1 - 2 * u) := by linarith
  have hg : exp 1 * expNegInvGlue (2 * (1 - 2 * u)) ≤ 1 / 2 := by
    rw [expNegInvGlue, if_neg hx.not_ge, ← exp_add]
    refine (exp_le_exp.2 (show 1 + -(2 * (1 - 2 * u))⁻¹ ≤ -1 by
      have : 2 ≤ (2 * (1 - 2 * u))⁻¹ := by
        rw [le_inv_comm₀ two_pos hx]
        linarith
      linarith)).trans ?_
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  rw [flatEnd, lt_sqrt (by linarith)]
  nlinarith

theorem deriv_flatEnd_pos {u : ℝ} (h₀ : 1 / 4 < u) (h₁ : u < 1 / 2) : 0 < deriv flatEnd u := by
  have hg : HasDerivAt expNegInvGlue
      ((2 * (1 - 2 * u))⁻¹ ^ 2 * expNegInvGlue (2 * (1 - 2 * u))) (2 * (1 - 2 * u)) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (2 * (1 - 2 * u))
  have hl : HasDerivAt (fun v : ℝ => 2 * (1 - 2 * v)) (2 * -(2 * 1)) u :=
    (((hasDerivAt_id u).const_mul 2).const_sub 1).const_mul 2
  have hc : HasDerivAt (fun v : ℝ => expNegInvGlue (2 * (1 - 2 * v)))
      ((2 * (1 - 2 * u))⁻¹ ^ 2 * expNegInvGlue (2 * (1 - 2 * u)) * (2 * -(2 * 1))) u :=
    HasDerivAt.comp (h := fun v : ℝ => 2 * (1 - 2 * v)) u hg hl
  have hd : HasDerivAt flatEnd _ u :=
    ((hc.const_mul (exp 1)).const_sub 1).sqrt (by linarith [glue_lt h₀])
  rw [hd.deriv]
  have hp : 0 < expNegInvGlue (2 * (1 - 2 * u)) := expNegInvGlue.pos_of_pos (by linarith)
  have hi : 0 < (2 * (1 - 2 * u))⁻¹ ^ 2 := pow_pos (inv_pos.2 (by linarith)) 2
  refine div_pos ?_ (mul_pos two_pos (sqrt_pos.2 ?_))
  · nlinarith [mul_pos (mul_pos (exp_pos 1) hi) hp]
  · linarith [glue_lt h₀]

theorem deriv_strandParam_pos {u : ℝ} (hu : |u| < 1 / 2) : 0 < deriv strandParam u := by
  have key : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 → 0 < deriv strandParam u := fun u h₀ h₁ => by
    rcases lt_or_ge u (3 / 8) with h | h
    · have : strandParam =ᶠ[𝓝 u] fun v => 3 / 2 * v := by
        filter_upwards [Ioo_mem_nhds (show -(3 / 8 : ℝ) < u by linarith) h] with v hv
        exact strandParam_of_abs_le (abs_le.2 ⟨hv.1.le, hv.2.le⟩)
      rw [this.deriv_eq, deriv_const_mul _ differentiableAt_fun_id, deriv_id'']
      norm_num
    · have he : strandParam =ᶠ[𝓝 u] upperParam := by
        filter_upwards [Ioi_mem_nhds (show 0 < u by linarith)] with v hv
        exact strandParam_of_nonneg (le_of_lt hv)
      have hm : HasDerivAt endShare (deriv endShare u) u :=
        (contDiff_endShare.differentiable (by simp) u).hasDerivAt
      have hf : HasDerivAt flatEnd (deriv flatEnd u) u :=
        ((contDiffAt_flatEnd (by linarith)).differentiableAt (by simp)).hasDerivAt
      have hd : HasDerivAt upperParam _ u :=
        ((hm.const_sub 1).mul ((hasDerivAt_id u).const_mul (3 / 2 : ℝ))).add (hm.mul hf)
      rw [he.deriv_eq, hd.deriv]
      have hm₀ : 0 ≤ deriv endShare u := by
        refine Monotone.deriv_nonneg fun v w hvw => smoothTransition.monotone ?_
        linarith
      have hb : 0 ≤ deriv endShare u * (flatEnd u - 3 / 2 * u) := by
        rcases le_or_gt u (7 / 16) with hu' | hu'
        · exact mul_nonneg hm₀ (sub_nonneg.2 (lt_flatEnd h hu').le)
        · have : endShare =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hu'] with v hv
            exact endShare_of_ge (le_of_lt hv)
          rw [this.deriv_eq, deriv_const, zero_mul]
      have hd₀ := deriv_flatEnd_pos (by linarith : 1 / 4 < u) h₁
      have hm₁ : endShare u ≤ 1 := smoothTransition.le_one _
      have hm₂ : 0 ≤ endShare u := smoothTransition.nonneg _
      simp only [id, mul_one]
      rcases hm₂.eq_or_lt with hz | hz
      · rw [← hz] at *
        nlinarith
      · nlinarith [mul_pos hz hd₀, mul_nonneg (sub_nonneg.2 hm₁) (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
  rcases le_or_gt 0 u with h | h
  · exact key u h (lt_of_abs_lt hu)
  · have hodd : strandParam = fun v => -strandParam (-v) := funext fun v => by
      rw [strandParam_neg, neg_neg]
    rw [hodd, deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact key (-u) (by linarith) (by linarith [neg_abs_le u])

theorem strictMonoOn_strandParam : StrictMonoOn strandParam (Icc (-(1 / 2)) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_strandParam.continuous.continuousOn
    fun u hu => deriv_strandParam_pos (by
      rw [interior_Icc] at hu
      exact abs_lt.2 ⟨hu.1, hu.2⟩)

theorem abs_strandParam_lt {u : ℝ} (hu : |u| < 1 / 2) : |strandParam u| < 1 := by
  rw [abs_lt] at hu ⊢
  constructor
  · rw [← strandParam_of_le_neg_half le_rfl]
    exact strictMonoOn_strandParam (by norm_num) ⟨hu.1.le, hu.2.le⟩ hu.1
  · rw [← strandParam_of_ge_half le_rfl]
    exact strictMonoOn_strandParam ⟨hu.1.le, hu.2.le⟩ (by norm_num) hu.2

theorem abs_strandParam_of_ge {u : ℝ} (hu : 1 / 2 ≤ |u|) : |strandParam u| = 1 := by
  rcases le_abs.1 hu with h | h
  · rw [strandParam_of_ge_half h, abs_one]
  · rw [strandParam_of_le_neg_half (by linarith), abs_neg, abs_one]

/-- Outside the middle the twisting is over. -/
theorem half_lt_strandParam {u : ℝ} (hu : 3 / 8 ≤ u) : 1 / 2 < strandParam u := by
  rcases le_or_gt u (1 / 2) with h | h
  · have := strictMonoOn_strandParam.monotoneOn (show (3 / 8 : ℝ) ∈ _ by norm_num)
      ⟨by linarith, h⟩ hu
    rw [strandParam_of_abs_le (by norm_num)] at this
    linarith
  · rw [strandParam_of_ge_half h.le]
    norm_num

/-- Near the ends the radius is the offset. -/
theorem strandRadius_strandParam {u : ℝ} (h₀ : 7 / 16 ≤ u) (h₁ : u < 1 / 2) :
    strandRadius (strandParam u) = 2 * u := by
  have hlt : strandParam u ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2
    (abs_strandParam_lt (abs_lt.2 ⟨by linarith, h₁⟩))
  rw [strandRadius, if_pos hlt, strandParam_of_nonneg (by linarith), upperParam_of_ge h₀,
    sq_flatEnd (by linarith), expNegInvGlue, if_neg (by linarith), sub_sub_cancel, ← exp_add,
    log_exp]
  have : 1 - 2 * u ≠ 0 := by linarith
  field_simp
  ring

/-! ### The radius, the share of the twisting and the height -/

theorem contDiffAt_strandRadius {a : ℝ} (ha : |a| < 1) : ContDiffAt ℝ ∞ strandRadius a := by
  have ha' : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
  have hlog : log (1 - a ^ 2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg a])
  have h : ContDiffAt ℝ ∞ (fun x : ℝ => 1 - 1 / (2 * (1 - log (1 - x ^ 2)))) a :=
    contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).log (by simp only [id]; linarith))))
      (by linarith))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_pow 2).continuousAt.eventually_lt continuousAt_const ha'] with x hx
  exact if_pos hx

theorem contDiff_twistShare : ContDiff ℝ ∞ twistShare :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem twistShare_of_ge {a : ℝ} (ha : 1 / 2 ≤ a) : twistShare a = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem twistShare_of_le {a : ℝ} (ha : a ≤ -(1 / 2)) : twistShare a = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The twisting is done at positive speed. -/
theorem deriv_twistShare_neg {a : ℝ} (ha : |a| < 1 / 2) : deriv twistShare a < 0 := by
  rw [abs_lt] at ha
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  set x := 1 / 2 - a with hx
  have hp : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos (by linarith)
  have hq : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
  have hd : HasDerivAt smoothTransition _ x :=
    (hg x).div ((hg x).add ((hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)))
      (smoothTransition.pos_denom x).ne'
  have hc : HasDerivAt twistShare _ a := hd.comp a ((hasDerivAt_id a).const_sub (1 / 2 : ℝ))
  rw [hc.deriv]
  refine mul_neg_of_pos_of_neg (div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2))
    (by norm_num)
  have e₁ : 0 < x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x) := by
    have : x⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    positivity
  have e₂ : 0 ≤ (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * expNegInvGlue x := by positivity
  show 0 < _ * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (_ + _)
  nlinarith

theorem strictAntiOn_twistShare : StrictAntiOn twistShare (Icc (-(1 / 2)) (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_twistShare.continuous.continuousOn
    fun a ha => deriv_twistShare_neg (by
      rw [interior_Icc] at ha
      exact abs_lt.2 ⟨ha.1, ha.2⟩)

theorem strandCoord_re (p : ℤ) (ε a : ℝ) :
    (strandCoord p ε a).re = ε * strandRadius a * cos (p * π * twistShare a) / 2 := by
  rw [strandCoord, Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  ring

theorem strandCoord_im (p : ℤ) (ε a : ℝ) : (strandCoord p ε a).im = ε * halfHeight p a := by
  rw [strandCoord, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, halfHeight]
  ring

theorem halfHeight_eq_zero (p : ℤ) {a : ℝ} (ha : 1 / 2 ≤ |a|) : halfHeight p a = 0 := by
  rcases le_abs.1 ha with h | h
  · simp [halfHeight, twistShare_of_ge h]
  · simp [halfHeight, twistShare_of_le (show a ≤ -(1 / 2) by linarith), sin_int_mul_pi]

theorem abs_halfHeight_le (p : ℤ) (a : ℝ) : |halfHeight p a| ≤ 1 / 2 := by
  rw [halfHeight, abs_div, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    (half_le_strandRadius a)), abs_two]
  have := mul_le_mul (strandRadius_le_one a) (abs_sin_le_one (p * π * twistShare a))
    (abs_nonneg _) zero_le_one
  linarith

theorem contDiff_halfHeight (p : ℤ) : ContDiff ℝ ∞ (halfHeight p) := by
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  rcases lt_or_ge |a| 1 with h | h
  · exact ((contDiffAt_strandRadius h).mul
      (contDiff_const.mul contDiff_twistShare).sin.contDiffAt).div_const 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt
      (show (1 / 2 : ℝ) < |a| by linarith)] with x hx
    exact halfHeight_eq_zero p hx.le

end Knot.PretzelCover

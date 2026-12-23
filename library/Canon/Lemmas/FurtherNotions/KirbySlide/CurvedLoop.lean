/-
The curve of a slide: one circle joined to a parallel of another by a cap and a cup.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.MirroredCurve
import Canon.Lemmas.FurtherNotions.KirbySlide.CurvedTube
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The curve of a slide

After a slide the strand that slides runs along the circle round the left hole, except for a small
arc on its right side; there it turns, by a cap, into a parallel of the circle round the right hole,
runs once round this hole, and turns back by a cup.  The closed curve that arises is isotopic to a
circle round both holes.

## Main definitions and results

* `FurtherNotions.KirbySlide.slideHalf`: the lower half of the curve, which is its own mirror image.
* `FurtherNotions.KirbySlide.curvedLoop`: the curve.
* `FurtherNotions.KirbySlide.isIsotopicIn_curvedLoop`: the curve is isotopic to a circle round both
  holes.
* `FurtherNotions.KirbySlide.curvedLoop_arc`, `FurtherNotions.KirbySlide.curvedLoop_strand`: its two parts.
-/

open Set Function TopologicalSpace Skein.CircleBand RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The real part of the value of the Möbius map at `ζ`. -/
theorem pencil_re (ζ : ℂ) :
    (pencil ζ).re = 9 / 5 * ((1 - ‖ζ‖ ^ 2) / (1 + 2 * ζ.re + ‖ζ‖ ^ 2)) := by
  have h := norm_one_add_sq ζ
  rw [Complex.sq_norm] at h
  rw [← h, pencil, show (9 / 5 : ℂ) = ((9 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.div_re, Complex.sq_norm, Complex.normSq_apply ζ]
  simp
  ring

/-- The imaginary part of the value of the Möbius map at `ζ`. -/
theorem pencil_im (ζ : ℂ) : (pencil ζ).im = -(18 / 5) * (ζ.im / (1 + 2 * ζ.re + ‖ζ‖ ^ 2)) := by
  have h := norm_one_add_sq ζ
  rw [Complex.sq_norm] at h
  rw [← h, pencil, show (9 / 5 : ℂ) = ((9 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul,
    Complex.div_im]
  simp
  ring

/-! ### The lower half of the curve -/

/-- The radius along the lower half of the curve: first `2`, then `1 / 2`. -/
def capRadius (τ : ℝ) : ℝ :=
  slideLevel (1 - smoothStep (1 / 3) (2 / 3) τ / 2)

/-- The angle along the lower half of the curve. -/
def capAngle (τ : ℝ) : ℝ :=
  (1 - arcHeight τ) / 8

/-- The lower half of the curve, for `-3 ≤ τ ≤ 4`. -/
def slideHalf (τ : ℝ) : ℂ :=
  pencil (capRadius τ * curve (capAngle τ))

/-- On the first part of the lower half the radius is `2`. -/
theorem capRadius_of_le {τ : ℝ} (h : τ ≤ 1 / 3) : capRadius τ = 2 := by
  rw [capRadius, smoothStep_of_le (by norm_num) h, zero_div, sub_zero, slideLevel_one]

/-- On the last part of the lower half the radius is `1 / 2`. -/
theorem capRadius_of_ge {τ : ℝ} (h : 2 / 3 ≤ τ) : capRadius τ = 1 / 2 := by
  rw [capRadius, smoothStep_of_ge (by norm_num) h, sub_half, slideLevel_half]

/-- The radius lies between `1 / 2` and `2`. -/
theorem capRadius_mem (τ : ℝ) : capRadius τ ∈ Icc (1 / 2 : ℝ) 2 := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) τ
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) τ
  rw [capRadius]
  constructor
  · conv_lhs => rw [← slideLevel_half]
    exact strictMono_slideLevel.monotone (by linarith)
  · conv_rhs => rw [← slideLevel_one]
    exact strictMono_slideLevel.monotone (by linarith)

/-- Before the middle of the lower half the radius is greater than one. -/
theorem one_lt_capRadius {τ : ℝ} (h : τ < 1 / 2) : 1 < capRadius τ := by
  refine slideLevel_three_quarters.symm.trans_lt (strictMono_slideLevel ?_)
  linarith [smoothStep_third_lt_half h]

/-- After the middle of the lower half the radius is less than one. -/
theorem capRadius_lt_one {τ : ℝ} (h : 1 / 2 < τ) : capRadius τ < 1 := by
  refine (strictMono_slideLevel ?_).trans_eq slideLevel_three_quarters
  linarith [half_lt_smoothStep_third h]

/-- Between the ends of the lower half the angle lies between `0` and `1 / 2`. -/
theorem capAngle_mem {τ : ℝ} (h : τ ∈ Ioo (-3 : ℝ) 4) : capAngle τ ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h1 := arcHeight_le_half τ
  have h2 : -3 < arcHeight τ := by
    rcases lt_or_ge τ 0 with h0 | h0
    · rw [arcHeight_of_le (by linarith)]
      exact h.1
    · rcases le_or_gt τ 1 with h1 | h1
      · linarith [arcHeight_nonneg ⟨h0, h1⟩]
      · rw [arcHeight_of_ge (by linarith)]
        linarith [h.2]
  constructor <;> rw [capAngle] <;> linarith

/-- Between the ends of the lower half, the point of the unit circle at its angle lies above the
real axis. -/
theorem im_curve_capAngle_pos {τ : ℝ} (h : τ ∈ Ioo (-3 : ℝ) 4) : 0 < (curve (capAngle τ)).im := by
  obtain ⟨h1, h2⟩ := capAngle_mem h
  have := Real.pi_pos
  rw [curve_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

/-- On the cap, the point of the unit circle at its angle has a real part that is not negative. -/
theorem re_curve_capAngle_nonneg {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (curve (capAngle τ)).re := by
  have h1 := arcHeight_nonneg h
  have h2 := arcHeight_le_half τ
  have := Real.pi_pos
  rw [curve_re, capAngle]
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

/-- The argument of the Möbius map along the lower half is never the pole `-1`. -/
theorem one_add_capRadius_ne_zero (τ : ℝ) : 1 + (capRadius τ : ℂ) * curve (capAngle τ) ≠ 0 := by
  have hn := norm_mul_curve (r := capRadius τ) (by linarith [(capRadius_mem τ).1]) (capAngle τ)
  rcases lt_trichotomy τ (1 / 2) with h | h | h
  · exact one_add_ne_zero (by rw [hn]; exact (one_lt_capRadius h).ne')
  · intro h0
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.zero_re] at h1
    have h2 := re_curve_capAngle_nonneg (τ := τ) ⟨by linarith, by linarith⟩
    nlinarith [(capRadius_mem τ).1]
  · exact one_add_ne_zero (by rw [hn]; exact (capRadius_lt_one h).ne)

/-- The radius is a smooth function. -/
theorem contDiff_capRadius : ContDiff ℝ ∞ capRadius :=
  contDiff_slideLevel.comp (contDiff_const.sub ((contDiff_smoothStep _ _).div_const 2))

/-- The angle is a smooth function. -/
theorem contDiff_capAngle : ContDiff ℝ ∞ capAngle :=
  (contDiff_const.sub contDiff_arcHeight).div_const 8

/-- The lower half of the curve is smooth. -/
theorem contDiff_slideHalf : ContDiff ℝ ∞ slideHalf := contDiff_iff_contDiffAt.2 fun τ =>
  (contDiffAt_pencil (one_add_capRadius_ne_zero τ)).comp τ
    ((Complex.ofRealCLM.contDiff.comp contDiff_capRadius).mul
    (contDiff_curve.comp contDiff_capAngle)).contDiffAt

/-- Between its ends the lower half of the curve lies below the real axis. -/
theorem im_slideHalf_neg {τ : ℝ} (h : τ ∈ Ioo (-3 : ℝ) 4) : (slideHalf τ).im < 0 := by
  have h1 := one_add_pos (one_add_capRadius_ne_zero τ)
  have h2 := im_curve_capAngle_pos h
  have h3 := (capRadius_mem τ).1
  rw [slideHalf, pencil_im, neg_mul, neg_lt_zero, Complex.im_ofReal_mul]
  have h4 : 0 < capRadius τ := by linarith
  positivity

/-- The real part increases along the lower half of the curve. -/
theorem deriv_re_slideHalf_pos {τ : ℝ} (h : τ ∈ Ioo (-3 : ℝ) 4) :
    0 < deriv (fun τ => (slideHalf τ).re) τ := by
  have h13 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  set m := deriv (smoothStep (1 / 3) (2 / 3)) τ with hm
  set a := deriv arcHeight τ with ha
  set r := capRadius τ with hr
  set C := (curve (capAngle τ)).re with hC
  set S := (curve (capAngle τ)).im with hS
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_slideLevel (1 - smoothStep (1 / 3) (2 / 3) τ / 2)
  have h1 : HasDerivAt capRadius (d * -(m / 2)) τ := hd'.comp τ
    ((((contDiff_smoothStep _ _).differentiable (by simp) τ).hasDerivAt.div_const 2).const_sub 1)
  have h2 : HasDerivAt capAngle (-a / 8) τ :=
    ((contDiff_arcHeight.differentiable (by simp) τ).hasDerivAt.const_sub 1).div_const 8
  have h3 : HasDerivAt (fun τ => (curve (capAngle τ)).re) (Real.pi / 4 * S * a) τ := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_curve (capAngle τ)).scomp τ h2)).congr_deriv ?_
    simp [hS]
    ring
  have hpos : 0 < 1 + 2 * (r * C) + r ^ 2 := by
    have := one_add_pos (one_add_capRadius_ne_zero τ)
    rwa [norm_mul_curve (by linarith [(capRadius_mem τ).1]), Complex.re_ofReal_mul] at this
  have hfun : (fun τ => (slideHalf τ).re) = fun τ => 9 / 5 * ((1 - capRadius τ ^ 2) /
      (1 + 2 * (capRadius τ * (curve (capAngle τ)).re) + capRadius τ ^ 2)) := by
    funext τ
    rw [slideHalf, pencil_re, norm_mul_curve (by linarith [(capRadius_mem τ).1]),
      Complex.re_ofReal_mul]
  have h4 := (((h1.pow 2).const_sub 1).div ((((h1.mul h3).const_mul 2).const_add 1).add (h1.pow 2))
    hpos.ne').const_mul (9 / 5)
  rw [hfun]
  refine lt_of_lt_of_eq ?_ h4.deriv.symm
  have hS0 := im_curve_capAngle_pos h
  have hr0 : 0 < r := by linarith [(capRadius_mem τ).1]
  have hm0 : 0 ≤ m := deriv_smoothStep_nonneg h13 τ
  have hpi := Real.pi_pos
  have hfirst : 0 ≤ d * m * (2 * r + C * (1 + r ^ 2)) := by
    by_cases h01 : τ ∈ Icc (0 : ℝ) 1
    · have hC0 : 0 ≤ C := re_curve_capAngle_nonneg h01
      positivity
    · have hm1 : m = 0 := by
        rcases lt_or_ge τ 0 with h0 | h0
        · exact deriv_smoothStep_of_lt h13 (by linarith)
        · exact deriv_smoothStep_of_gt h13 (by linarith [not_le.1 fun h1 => h01 ⟨h0, h1⟩])
      rw [hm1, mul_zero, zero_mul]
  have key : 0 < d * m * (2 * r + C * (1 + r ^ 2)) +
      2 * r * ((r ^ 2 - 1) * a) * (Real.pi / 4 * S) := by
    rcases lt_trichotomy τ (1 / 2) with h0 | h0 | h0
    · have h5 : 0 < r ^ 2 - 1 := by nlinarith [one_lt_capRadius h0]
      have h6 : 0 < a := deriv_arcHeight_pos h0
      have : 0 < 2 * r * ((r ^ 2 - 1) * a) * (Real.pi / 4 * S) := by positivity
      linarith
    · have h5 : a = 0 := by rw [ha, h0, deriv_arcHeight_half]
      have h6 : 0 < m := deriv_smoothStep_pos h13 ⟨by linarith, by linarith⟩
      have hC0 : 0 ≤ C := re_curve_capAngle_nonneg ⟨by linarith, by linarith⟩
      rw [h5, mul_zero, mul_zero, zero_mul, add_zero]
      positivity
    · have h5 : 0 < 1 - r ^ 2 := by nlinarith [capRadius_lt_one h0]
      have h6 : a < 0 := deriv_arcHeight_neg h0
      have : 0 < 2 * r * ((1 - r ^ 2) * -a) * (Real.pi / 4 * S) :=
        mul_pos (mul_pos (by positivity) (mul_pos h5 (by linarith))) (by positivity)
      linarith
  refine mul_pos (by norm_num) (div_pos (lt_of_lt_of_eq key ?_) (pow_pos hpos 2))
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← hr, ← hC]
  ring

/-- The first part of the lower half runs along the image of the circle of radius `2`. -/
theorem slideHalf_of_le {τ : ℝ} (h : τ ≤ 1 / 3) :
    slideHalf τ = pencil ((2 : ℝ) * curve ((1 - τ) / 8)) := by
  rw [slideHalf, capRadius_of_le h, capAngle, arcHeight_of_le h]

/-- The last part of the lower half runs along the image of the circle of radius `1 / 2`. -/
theorem slideHalf_of_ge {τ : ℝ} (h : 2 / 3 ≤ τ) :
    slideHalf τ = pencil ((1 / 2 : ℝ) * curve (τ / 8)) := by
  rw [slideHalf, capRadius_of_ge h, capAngle, arcHeight_of_ge h, sub_sub_cancel]

/-- The unit circle is at `-1` for the parameter `1 / 2`. -/
theorem curve_half : curve (1 / 2) = -1 := by
  have h := curve_add_half 0
  rwa [zero_add, curve_zero] at h

/-- The lower half of the curve starts at `-27 / 5`. -/
theorem slideHalf_neg_three : slideHalf (-3) = (-27 / 5 : ℝ) := by
  rw [slideHalf_of_le (by norm_num), show (1 - (-3 : ℝ)) / 8 = 1 / 2 by norm_num, curve_half,
    pencil]
  push_cast
  norm_num

/-- The lower half of the curve ends at `27 / 5`. -/
theorem slideHalf_four : slideHalf 4 = (27 / 5 : ℝ) := by
  rw [slideHalf_of_ge (by norm_num), show (4 : ℝ) / 8 = 1 / 2 by norm_num, curve_half, pencil]
  push_cast
  norm_num

/-- The lower half of the curve runs strictly from the left to the right. -/
theorem strictMonoOn_re_slideHalf : StrictMonoOn (fun τ => (slideHalf τ).re) (Icc (-3) 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Complex.continuous_re.comp contDiff_slideHalf.continuous).continuousOn fun τ hτ => ?_
  rw [interior_Icc] at hτ
  exact deriv_re_slideHalf_pos hτ

/-- Between its ends the lower half of the curve lies strictly between the vertical lines through
them. -/
theorem re_slideHalf_mem {τ : ℝ} (h : τ ∈ Ioo (-3 : ℝ) 4) :
    (slideHalf τ).re ∈ Ioo (-27 / 5 : ℝ) (27 / 5) := by
  have h1 := strictMonoOn_re_slideHalf ⟨le_rfl, by norm_num⟩ ⟨h.1.le, h.2.le⟩ h.1
  have h2 := strictMonoOn_re_slideHalf ⟨h.1.le, h.2.le⟩ ⟨by norm_num, le_rfl⟩ h.2
  simp only [slideHalf_neg_three, slideHalf_four, Complex.ofReal_re] at h1 h2
  exact ⟨h1, h2⟩

/-- The lower half of the curve runs outside the discs of radius `12 / 5` round the two holes. -/
theorem slideHalf_mem (τ : ℝ) : ‖slideHalf τ‖ ≤ 27 / 5 ∧ 12 / 5 ≤ ‖slideHalf τ + 3‖ ∧
    12 / 5 ≤ ‖slideHalf τ - 3‖ := by
  have h0 := one_add_capRadius_ne_zero τ
  obtain ⟨h1, h2⟩ := capRadius_mem τ
  have hr : 0 < capRadius τ := by linarith
  have key := norm_pencil_add_sq h0
  have hpos := one_add_pos h0
  rw [norm_mul_curve hr.le, Complex.re_ofReal_mul] at key hpos
  have hC : -1 ≤ (curve (capAngle τ)).re := by
    have := curve_re_sq_add_im_sq (capAngle τ)
    nlinarith
  have k0 := key 0
  have k3 := key 3
  have k3' := key (-3)
  rw [Complex.ofReal_zero, add_zero] at k0
  rw [Complex.ofReal_neg, ← sub_eq_add_neg] at k3'
  push_cast at k3 k3'
  have hle : ∀ {a b D : ℝ}, 0 ≤ b → 0 < D → a ^ 2 * D ≤ b ^ 2 * D → a ≤ b := fun hb hD h =>
    le_of_sq_le_sq (le_of_mul_le_mul_right h hD) hb
  refine ⟨hle (by norm_num) hpos ?_, hle (norm_nonneg _) hpos ?_, hle (norm_nonneg _) hpos ?_⟩
  · rw [slideHalf, k0]
    have h3 : 0 ≤ 2 + 5 * (capRadius τ * (curve (capAngle τ)).re) + 2 * capRadius τ ^ 2 := by
      by_cases h01 : τ ∈ Icc (0 : ℝ) 1
      · have := mul_nonneg hr.le (re_curve_capAngle_nonneg h01)
        positivity
      · rcases lt_or_ge τ 0 with h | h
        · rw [capRadius_of_le (by linarith)]
          linarith
        · rw [capRadius_of_ge (by linarith [not_le.1 fun h1 => h01 ⟨h, h1⟩])]
          linarith
    linarith
  · rw [slideHalf, k3]
    nlinarith
  · rw [slideHalf, k3']
    nlinarith

/-- The lower half of the curve has no point where its velocity vanishes. -/
theorem deriv_slideHalf_ne_zero (τ : ℝ) : deriv slideHalf τ ≠ 0 := by
  have hne := one_add_capRadius_ne_zero τ
  by_cases h1 : τ ∈ Ioo (-3 : ℝ) 4
  · intro h0
    have h2 := (contDiff_slideHalf.differentiable (by simp) τ).hasDerivAt
    rw [h0] at h2
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ h2
    exact (deriv_re_slideHalf_pos h1).ne' (h3.deriv.trans (map_zero _))
  · rcases lt_or_ge τ 0 with h0 | h0
    · rw [(show slideHalf =ᶠ[𝓝 τ] fun τ => pencil ((2 : ℝ) * curve ((1 - τ) / 8)) by
        filter_upwards [eventually_lt_nhds h0] with σ hσ using
          slideHalf_of_le (by linarith)).deriv_eq]
      rw [capRadius_of_le (by linarith), capAngle, arcHeight_of_le (by linarith)] at hne
      exact deriv_pencil_ne_zero (a := fun τ => (1 - τ) / 8) two_ne_zero hne
        (((hasDerivAt_id' τ).const_sub 1).div_const 8) (by norm_num)
    · have h2 : 1 < τ := by
        by_contra h3
        exact h1 ⟨by linarith, by linarith⟩
      rw [(show slideHalf =ᶠ[𝓝 τ] fun τ => pencil ((1 / 2 : ℝ) * curve (τ / 8)) by
        filter_upwards [eventually_gt_nhds h2] with σ hσ using
          slideHalf_of_ge (by linarith)).deriv_eq]
      rw [capRadius_of_ge (by linarith), capAngle, arcHeight_of_ge (by linarith),
        sub_sub_cancel] at hne
      exact deriv_pencil_ne_zero (a := fun τ => τ / 8) (by norm_num) hne
        ((hasDerivAt_id' τ).div_const 8) (by norm_num)

/-- Beyond its two ends the lower half of the curve is continued by its mirror image. -/
theorem slideHalf_reflect {x : ℝ} (h : |x| < 1) :
    slideHalf (-3 - x) = (starRingEnd ℂ) (slideHalf (-3 + x)) ∧
      slideHalf (4 + x) = (starRingEnd ℂ) (slideHalf (4 - x)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have key : ∀ y : ℝ, (starRingEnd ℂ) (curve y) = curve (1 - y) := fun y => by
    rw [← curve_neg, ← periodic_curve (-y), neg_add_eq_sub]
  constructor
  · rw [slideHalf_of_le (by linarith), slideHalf_of_le (by linarith), ← pencil_conj, map_mul,
      Complex.conj_ofReal, key]
    ring_nf
  · rw [slideHalf_of_ge (by linarith), slideHalf_of_ge (by linarith), ← pencil_conj, map_mul,
      Complex.conj_ofReal, key]
    ring_nf

/-! ### The curve is lifted to a round circle -/

/-- The square of the factor by which the heights of the curve are multiplied to make it round. -/
def slideLift (τ : ℝ) : ℝ :=
  if τ < 0 then (27 / 5 - (slideHalf τ).re) / (-3 / 5 - (slideHalf τ).re)
  else if 1 < τ then (27 / 5 + (slideHalf τ).re) / ((slideHalf τ).re - 3 / 5)
  else ((27 / 5) ^ 2 - (slideHalf τ).re ^ 2) / (slideHalf τ).im ^ 2

/-- The square of the factor of the heights, on the part before the cap. -/
theorem slideLift_of_lt {τ : ℝ} (h : τ < 0) :
    slideLift τ = (27 / 5 - (slideHalf τ).re) / (-3 / 5 - (slideHalf τ).re) :=
  if_pos h

/-- The square of the factor of the heights, on the part behind the cap. -/
theorem slideLift_of_gt {τ : ℝ} (h : 1 < τ) :
    slideLift τ = (27 / 5 + (slideHalf τ).re) / ((slideHalf τ).re - 3 / 5) := by
  rw [slideLift, if_neg (by linarith), if_pos h]

/-- The square of the height of the curve on its first part, a circle with the diameter from
`-27 / 5` to `-3 / 5`. -/
theorem slideHalf_im_sq_of_le {τ : ℝ} (h : τ ≤ 1 / 3) :
    (slideHalf τ).im ^ 2 = (-3 / 5 - (slideHalf τ).re) * (27 / 5 + (slideHalf τ).re) := by
  have h1 : slideHalf τ ∈ Metric.sphere (((-3 : ℝ) : ℂ)) (12 / 5) := by
    rw [← range_pencil (r := 2) two_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨_, (slideHalf_of_le h).symm⟩
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
    Complex.normSq_apply] at h1
  simp at h1
  linarith

/-- The square of the height of the curve on its last part, a circle with the diameter from `3 / 5`
to `27 / 5`. -/
theorem slideHalf_im_sq_of_ge {τ : ℝ} (h : 2 / 3 ≤ τ) :
    (slideHalf τ).im ^ 2 = ((slideHalf τ).re - 3 / 5) * (27 / 5 - (slideHalf τ).re) := by
  have h1 : slideHalf τ ∈ Metric.sphere (((3 : ℝ) : ℂ)) (12 / 5) := by
    rw [← range_pencil (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    exact ⟨_, (slideHalf_of_ge h).symm⟩
  rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
    Complex.normSq_apply] at h1
  simp at h1
  linarith

/-- Between the ends, the square of the factor is that of the height of the round circle divided by
that of the height of the curve. -/
theorem slideLift_eq {τ : ℝ} (h : τ ∈ Ioo (-3 : ℝ) 4) :
    slideLift τ = ((27 / 5) ^ 2 - (slideHalf τ).re ^ 2) / (slideHalf τ).im ^ 2 := by
  have h1 := re_slideHalf_mem h
  have h2 := pow_pos (neg_pos.2 (im_slideHalf_neg h)) 2
  rw [neg_sq] at h2
  rw [slideLift]
  split_ifs with h3 h4
  · rw [slideHalf_im_sq_of_le (by linarith)] at h2 ⊢
    have h5 : 0 < 27 / 5 + (slideHalf τ).re := by linarith [h1.1]
    rw [div_eq_div_iff (pos_of_mul_pos_left h2 h5.le).ne' h2.ne']
    ring
  · rw [slideHalf_im_sq_of_ge (by linarith)] at h2 ⊢
    have h5 : 0 < 27 / 5 - (slideHalf τ).re := by linarith [h1.2]
    rw [div_eq_div_iff (pos_of_mul_pos_left h2 h5.le).ne' h2.ne']
    ring
  · rfl

/-- Only the two ends of the closed interval lie outside the open one. -/
theorem eq_or_eq_of_notMem_Ioo {τ : ℝ} (h : τ ∈ Icc (-3 : ℝ) 4) (h' : τ ∉ Ioo (-3 : ℝ) 4) :
    τ = -3 ∨ τ = 4 := by
  by_contra h1
  rw [not_or] at h1
  exact h' ⟨lt_of_le_of_ne h.1 (Ne.symm h1.1), lt_of_le_of_ne h.2 h1.2⟩

/-- The square of the height of the curve times the square of the factor is the square of the height
of the round circle. -/
theorem slideLift_mul {τ : ℝ} (h : τ ∈ Icc (-3 : ℝ) 4) :
    slideLift τ * (slideHalf τ).im ^ 2 = (27 / 5) ^ 2 - (slideHalf τ).re ^ 2 := by
  by_cases h1 : τ ∈ Ioo (-3 : ℝ) 4
  · rw [slideLift_eq h1, div_mul_cancel₀ _ (pow_ne_zero 2 (im_slideHalf_neg h1).ne)]
  · rcases eq_or_eq_of_notMem_Ioo h h1 with rfl | rfl
    · rw [slideHalf_neg_three, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    · rw [slideHalf_four, Complex.ofReal_re, Complex.ofReal_im]
      norm_num

/-- The square of the factor is at least one: the curve lies inside the round circle. -/
theorem one_le_slideLift {τ : ℝ} (h : τ ∈ Icc (-3 : ℝ) 4) : 1 ≤ slideLift τ := by
  by_cases h1 : τ ∈ Ioo (-3 : ℝ) 4
  · have h2 := (slideHalf_mem τ).1
    have h3 := pow_pos (neg_pos.2 (im_slideHalf_neg h1)) 2
    rw [neg_sq] at h3
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply] at h2
    rw [slideLift_eq h1, one_le_div h3]
    linarith
  · rcases eq_or_eq_of_notMem_Ioo h h1 with rfl | rfl
    · rw [slideLift_of_lt (by norm_num), slideHalf_neg_three, Complex.ofReal_re]
      norm_num
    · rw [slideLift_of_gt (by norm_num), slideHalf_four, Complex.ofReal_re]
      norm_num

/-- The square of the factor is smooth at each point of the lower half, the ends included. -/
theorem contDiffAt_slideLift {τ : ℝ} (h : τ ∈ Icc (-3 : ℝ) 4) : ContDiffAt ℝ ∞ slideLift τ := by
  have hre : ContDiffAt ℝ ∞ (fun τ => (slideHalf τ).re) τ :=
    (Complex.reCLM.contDiff.comp contDiff_slideHalf).contDiffAt
  have him : ContDiffAt ℝ ∞ (fun τ => (slideHalf τ).im) τ :=
    (Complex.imCLM.contDiff.comp contDiff_slideHalf).contDiffAt
  by_cases h1 : τ ∈ Ioo (-3 : ℝ) 4
  · refine (((contDiffAt_const (c := (27 / 5) ^ 2)).sub (hre.pow 2)).div (him.pow 2)
      (pow_ne_zero 2 (im_slideHalf_neg h1).ne)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1.1 h1.2] with σ hσ using slideLift_eq hσ
  · rcases eq_or_eq_of_notMem_Ioo h h1 with rfl | rfl
    · refine (((contDiffAt_const (c := 27 / 5)).sub hre).div
        ((contDiffAt_const (c := -3 / 5)).sub hre) ?_).congr_of_eventuallyEq ?_
      · rw [slideHalf_neg_three, Complex.ofReal_re]
        norm_num
      · filter_upwards [eventually_lt_nhds (show (-3 : ℝ) < 0 by norm_num)] with σ hσ
        exact slideLift_of_lt hσ
    · refine (((contDiffAt_const (c := 27 / 5)).add hre).div
        (hre.sub (contDiffAt_const (c := 3 / 5))) ?_).congr_of_eventuallyEq ?_
      · rw [slideHalf_four, Complex.ofReal_re]
        norm_num
      · filter_upwards [eventually_gt_nhds (show (1 : ℝ) < 4 by norm_num)] with σ hσ
        exact slideLift_of_gt hσ

/-- The lower halves of closed curves that lead from the curve of a slide to a round circle. -/
def slideFamily (p : ℝ × ℝ) : ℂ :=
  ((slideHalf (7 * p.1 - 3)).re : ℂ) + (((slideHalf (7 * p.1 - 3)).im *
    (1 - p.2 + p.2 * √(slideLift (7 * p.1 - 3))) : ℝ) : ℂ) * Complex.I

/-- The parameters of the family are sent to those of the lower half. -/
theorem mem_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 7 * t - 3 ∈ Icc (-3 : ℝ) 4 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The family keeps the real parts of the lower half. -/
theorem slideFamily_re (p : ℝ × ℝ) : (slideFamily p).re = (slideHalf (7 * p.1 - 3)).re := by
  simp [slideFamily]

/-- The family multiplies the heights of the lower half by a factor between one and that of the
round circle. -/
theorem slideFamily_im (p : ℝ × ℝ) : (slideFamily p).im = (slideHalf (7 * p.1 - 3)).im *
    (1 - p.2 + p.2 * √(slideLift (7 * p.1 - 3))) := by
  simp [slideFamily]

/-- Parameters at which the lower half takes conjugate values, with the same factor, give conjugate
values of the family. -/
theorem slideFamily_conj {t t' : ℝ} (u : ℝ)
    (h : slideHalf (7 * t - 3) = (starRingEnd ℂ) (slideHalf (7 * t' - 3)))
    (h' : slideLift (7 * t - 3) = slideLift (7 * t' - 3)) :
    slideFamily (t, u) = (starRingEnd ℂ) (slideFamily (t', u)) := by
  apply Complex.ext
  · rw [Complex.conj_re, slideFamily_re, slideFamily_re, h, Complex.conj_re]
  · rw [Complex.conj_im, slideFamily_im, slideFamily_im, h', h, Complex.conj_im, neg_mul]

/-- The family consists of lower halves of smooth closed curves. -/
theorem isHalfLoop_slideFamily : IsHalfLoop slideFamily (1 / 7) where
  pos := by norm_num
  le_half := by norm_num
  apply_neg t u ht := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have h3 := (slideHalf_reflect (x := 7 * t) (abs_lt.2 ⟨by linarith, by linarith⟩)).1
    rw [show -3 - 7 * t = 7 * -t - 3 by ring, neg_add_eq_sub] at h3
    refine slideFamily_conj u h3 ?_
    rw [slideLift_of_lt (by linarith), slideLift_of_lt (by linarith), h3, Complex.conj_re]
  apply_one_add t u ht := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have h3 := (slideHalf_reflect (x := 7 * t) (abs_lt.2 ⟨by linarith, by linarith⟩)).2
    rw [show 4 + 7 * t = 7 * (1 + t) - 3 by ring, show 4 - 7 * t = 7 * (1 - t) - 3 by ring] at h3
    refine slideFamily_conj u h3 ?_
    rw [slideLift_of_gt (by linarith), slideLift_of_gt (by linarith), h3, Complex.conj_re]
  contDiffAt t ht u := by
    have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 7 * p.1 - 3 :=
      (contDiff_const.mul contDiff_fst).sub contDiff_const
    have h1 := one_le_slideLift (mem_of_mem_Icc ht)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => slideLift (7 * p.1 - 3)) (t, u) :=
      ContDiffAt.comp (g := slideLift) (t, u) (contDiffAt_slideLift (mem_of_mem_Icc ht))
        hτ.contDiffAt
    have h3 := contDiff_slideHalf.comp hτ
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (Complex.reCLM.contDiff.comp h3).contDiffAt).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((Complex.imCLM.contDiff.comp h3).contDiffAt.mul ((contDiffAt_const.sub contDiffAt_snd).add
          (contDiffAt_snd.mul (h2.sqrt (by positivity)))))).mul contDiffAt_const)

/-- The family starts with the lower half of the curve of the slide. -/
theorem slideFamily_zero (t : ℝ) : slideFamily (t, 0) = slideHalf (7 * t - 3) := by
  apply Complex.ext
  · rw [slideFamily_re]
  · rw [slideFamily_im]
    simp

/-- Each curve of the family runs strictly from the left to the right. -/
theorem strictMonoOn_re_slideFamily (u : ℝ) :
    StrictMonoOn (fun t => (slideFamily (t, u)).re) (Icc 0 1) := fun t ht t' ht' h => by
  simp only [slideFamily_re]
  exact strictMonoOn_re_slideHalf (mem_of_mem_Icc ht) (mem_of_mem_Icc ht') (by linarith)

/-- The factor by which the heights are multiplied. -/
theorem one_le_factor {u τ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : τ ∈ Icc (-3 : ℝ) 4) :
    1 ≤ 1 - u + u * √(slideLift τ) ∧ 1 - u + u * √(slideLift τ) ≤ √(slideLift τ) := by
  have h1 : 1 ≤ √(slideLift τ) := Real.one_le_sqrt.2 (one_le_slideLift h)
  constructor <;> nlinarith [hu.1, hu.2]

/-- Between its ends each curve of the family lies below the real axis. -/
theorem im_slideFamily_neg {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (slideFamily (t, u)).im < 0 := by
  rw [slideFamily_im]
  exact mul_neg_of_neg_of_pos (im_slideHalf_neg ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (one_pos.trans_le (one_le_factor hu (mem_of_mem_Icc ⟨ht.1.le, ht.2.le⟩)).1)

/-- The curves of the family have no point where their velocity vanishes. -/
theorem deriv_slideFamily_ne_zero {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun t => slideFamily (t, u)) t ≠ 0 := by
  intro h0
  have hτ : HasDerivAt (fun t : ℝ => 7 * t - 3) 7 t := by
    simpa using ((hasDerivAt_id' t).const_mul 7).sub_const 3
  have hd : DifferentiableAt ℝ (fun t => slideFamily (t, u)) t :=
    DifferentiableAt.comp (g := slideFamily) (f := fun t : ℝ => (t, u)) t
      ((isHalfLoop_slideFamily.contDiffAt t ht u).differentiableAt (by simp)) (by fun_prop)
  have hc := hd.hasDerivAt
  rw [h0] at hc
  have hre : HasDerivAt (fun t => (slideFamily (t, u)).re) 0 t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have him : HasDerivAt (fun t => (slideFamily (t, u)).im) 0 t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  simp only [slideFamily_re] at hre
  simp only [slideFamily_im] at him
  have hs := (contDiff_slideHalf.differentiable (by simp) (7 * t - 3)).hasDerivAt
  have hsre : HasDerivAt (fun τ => (slideHalf τ).re) (deriv slideHalf (7 * t - 3)).re (7 * t - 3) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hs
  have hsim : HasDerivAt (fun τ => (slideHalf τ).im) (deriv slideHalf (7 * t - 3)).im (7 * t - 3) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hs
  have hre' := hsre.comp t hτ
  have him' := hsim.comp t hτ
  have h1 : (deriv slideHalf (7 * t - 3)).re = 0 := by
    have := hre.unique hre'
    linarith
  have h2 : 7 * t - 3 ∉ Ioo (-3 : ℝ) 4 := fun h => by
    have := deriv_re_slideHalf_pos h
    rw [hsre.deriv, h1] at this
    exact lt_irrefl _ this
  have h3 : (slideHalf (7 * t - 3)).im = 0 := by
    rcases eq_or_eq_of_notMem_Ioo (mem_of_mem_Icc ht) h2 with h | h
    · rw [h, slideHalf_neg_three, Complex.ofReal_im]
    · rw [h, slideHalf_four, Complex.ofReal_im]
  have hm : DifferentiableAt ℝ (fun t => 1 - u + u * √(slideLift (7 * t - 3))) t := by
    have h4 := one_le_slideLift (mem_of_mem_Icc ht)
    have h5 : DifferentiableAt ℝ (fun t => slideLift (7 * t - 3)) t :=
      DifferentiableAt.comp (g := slideLift) t
        ((contDiffAt_slideLift (mem_of_mem_Icc ht)).differentiableAt (by simp)) hτ.differentiableAt
    exact ((h5.sqrt (by positivity)).const_mul u).const_add (1 - u)
  have hmul := him'.mul hm.hasDerivAt
  have h4 := him.unique hmul
  simp only [comp_apply, h3, zero_mul, add_zero] at h4
  have h5 := (mul_eq_zero.1 h4.symm).resolve_right
    (one_pos.trans_le (one_le_factor hu (mem_of_mem_Icc ht)).1).ne'
  exact deriv_slideHalf_ne_zero (7 * t - 3)
    (Complex.ext h1 ((mul_eq_zero.1 h5).resolve_right (by norm_num)))

/-- The curves of the family stay in the disc of radius `27 / 5` and at the distance `12 / 5` or
more from the centres `-3` and `3` of the two holes. -/
theorem norm_slideFamily {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖slideFamily (t, u)‖ ≤ 27 / 5 ∧ 12 / 5 ≤ ‖slideFamily (t, u) + 3‖ ∧
      12 / 5 ≤ ‖slideFamily (t, u) - 3‖ := by
  have hτ := mem_of_mem_Icc ht
  obtain ⟨h1, h2, h3⟩ := slideHalf_mem (7 * t - 3)
  obtain ⟨h4, h5⟩ := one_le_factor hu hτ
  have h6 := slideLift_mul hτ
  have h7 := one_le_slideLift hτ
  set X := (slideHalf (7 * t - 3)).re with hX
  set Y := (slideHalf (7 * t - 3)).im with hY
  set m := 1 - u + u * √(slideLift (7 * t - 3))
  have h8 : Y ^ 2 ≤ (Y * m) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg Y) (one_le_pow₀ h4)
  have h9 : (Y * m) ^ 2 ≤ (27 / 5) ^ 2 - X ^ 2 := by
    rw [mul_pow, ← h6, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Y)
    calc m ^ 2 ≤ √(slideLift (7 * t - 3)) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
      _ = _ := Real.sq_sqrt (by linarith)
  have key : ∀ (z : ℂ) (c : ℝ), ‖z + c‖ ^ 2 = (z.re + c) ^ 2 + z.im ^ 2 := fun z c => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have k0 := key (slideFamily (t, u)) 0
  have k3 := key (slideFamily (t, u)) 3
  have k3' := key (slideFamily (t, u)) (-3)
  have l3 := key (slideHalf (7 * t - 3)) 3
  have l3' := key (slideHalf (7 * t - 3)) (-3)
  rw [slideFamily_re, slideFamily_im] at k0 k3 k3'
  rw [Complex.ofReal_zero, add_zero] at k0
  rw [Complex.ofReal_neg, ← sub_eq_add_neg] at k3' l3'
  push_cast at k3 k3' l3 l3'
  refine ⟨le_of_sq_le_sq ?_ (by norm_num), h2.trans (le_of_sq_le_sq ?_ (norm_nonneg _)),
    h3.trans (le_of_sq_le_sq ?_ (norm_nonneg _))⟩
  · rw [k0]
    linarith
  · rw [k3, l3]
    linarith
  · rw [k3', l3']
    linarith

/-! ### The closed curve -/

/-- The closed curve of a slide, of period `1`. -/
def curvedLoop (s : ℝ) : ℂ :=
  mirrored slideFamily (s + 3 / 14, 0)

/-- The closed curve is smooth. -/
theorem contDiff_curvedLoop : ContDiff ℝ ∞ curvedLoop :=
  isHalfLoop_slideFamily.contDiff_mirrored.comp
    ((contDiff_id.add contDiff_const).prodMk contDiff_const)

/-- The closed curve has period `1`. -/
theorem periodic_curvedLoop : Periodic curvedLoop 1 := fun s => by
  rw [curvedLoop, add_right_comm]
  exact FiniteTypeFoundations.periodicGlue_periodic _ _ _ _

/-- The closed curve takes a value twice only after full periods. -/
theorem curvedLoop_inj {s s' : ℝ} (h : curvedLoop s = curvedLoop s') : ∃ k : ℤ, s' = s + k := by
  obtain ⟨k, hk⟩ := isHalfLoop_slideFamily.mirrored_inj (strictMonoOn_re_slideFamily 0)
    (fun t ht => (im_slideFamily_neg ⟨le_rfl, zero_le_one⟩ ht).ne) h
  exact ⟨k, by linarith⟩

/-- The closed curve has no point where its velocity vanishes. -/
theorem deriv_curvedLoop_ne_zero (s : ℝ) : deriv curvedLoop s ≠ 0 := by
  have h := isHalfLoop_slideFamily.deriv_mirrored_ne_zero
    (fun t ht => deriv_slideFamily_ne_zero (u := 0) ⟨le_rfl, zero_le_one⟩ ht) (s + 3 / 14)
  rwa [← deriv_comp_add_const] at h

/-- The closed curve runs through the points of the first curve of the family and of its mirror
image. -/
theorem range_curvedLoop : range curvedLoop = range fun s => mirrored slideFamily (s, 0) :=
  (add_right_surjective (3 / 14 : ℝ)).range_comp fun s => mirrored slideFamily (s, 0)

/-- The last curve of the family and its mirror image form the circle of radius `27 / 5` round the
origin. -/
theorem range_mirrored_one :
    (range fun s => mirrored slideFamily (s, 1)) = Metric.sphere 0 (27 / 5) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him : ∀ t ∈ Icc (0 : ℝ) 1, (slideFamily (t, 1)).im ^ 2 =
      (27 / 5) ^ 2 - (slideFamily (t, 1)).re ^ 2 := fun t ht => by
    have h1 := one_le_slideLift (mem_of_mem_Icc ht)
    rw [slideFamily_im, slideFamily_re, sub_self, zero_add, one_mul, mul_pow, Real.sq_sqrt
      (by linarith), mul_comm]
    exact slideLift_mul (mem_of_mem_Icc ht)
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖slideFamily (t, 1)‖ = 27 / 5 := fun t ht => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hsq, him t ht]
    ring
  rw [isHalfLoop_slideFamily.range_mirrored]
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hnorm t ht
    · exact (Complex.norm_conj _).trans (hnorm t ht)
  · intro hz
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq hz)
    obtain ⟨τ, hτ, hτz⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 4)
      (Complex.continuous_re.comp contDiff_slideHalf.continuous).continuousOn
      (show z.re ∈ _ by
        simp only [comp_apply, slideHalf_neg_three, slideHalf_four, Complex.ofReal_re]
        exact ⟨by linarith [hre.1], hre.2⟩)
    have ht : (τ + 3) / 7 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hr : (slideFamily ((τ + 3) / 7, 1)).re = z.re := by
      rw [slideFamily_re, ← hτz, mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0),
        add_sub_cancel_right]
      rfl
    have hi : z.im ^ 2 = (slideFamily ((τ + 3) / 7, 1)).im ^ 2 := by
      rw [him _ ht, hr, ← hz, hsq]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hi with h | h
    · exact .inl ⟨_, ht, Complex.ext hr h.symm⟩
    · exact .inr ⟨_, ht, Complex.ext ((Complex.conj_re _).trans hr)
        ((Complex.conj_im _).trans h.symm)⟩

/-- The mirror images of the curves of the family stay in the same disc and as far from the two
holes. -/
theorem norm_conj_slideFamily {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(starRingEnd ℂ) (slideFamily (t, u))‖ ≤ 27 / 5 ∧
      12 / 5 ≤ ‖(starRingEnd ℂ) (slideFamily (t, u)) + 3‖ ∧
      12 / 5 ≤ ‖(starRingEnd ℂ) (slideFamily (t, u)) - 3‖ := by
  obtain ⟨h1, h2, h3⟩ := norm_slideFamily hu ht
  rw [← Complex.norm_conj, map_add, map_ofNat] at h2
  rw [← Complex.norm_conj, map_sub, map_ofNat] at h3
  exact ⟨(Complex.norm_conj _).trans_le h1, h2, h3⟩

/-- The closed curve stays in the disc of radius `27 / 5` and at the distance `12 / 5` or more from
the centres of the two holes. -/
theorem norm_curvedLoop (s : ℝ) : ‖curvedLoop s‖ ≤ 27 / 5 ∧ 12 / 5 ≤ ‖curvedLoop s + 3‖ ∧
    12 / 5 ≤ ‖curvedLoop s - 3‖ := by
  have h : curvedLoop s ∈ range fun s => mirrored slideFamily (s, 0) := ⟨_, rfl⟩
  rw [isHalfLoop_slideFamily.range_mirrored] at h
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ <;> rw [← h]
  exacts [norm_slideFamily ⟨le_rfl, zero_le_one⟩ ht, norm_conj_slideFamily ⟨le_rfl, zero_le_one⟩ ht]

/-- **The curve of a slide is isotopic to a circle round both holes.** -/
theorem isIsotopicIn_curvedLoop {W : Opens ℂ} {w : ℝ} (hw : 0 < w) (hw1 : w < 1)
    (hW : ∀ z, ‖z‖ ≤ 27 / 5 → 12 / 5 ≤ ‖z + 3‖ → 12 / 5 ≤ ‖z - 3‖ → z ∈ W) :
    IsIsotopicIn (thick W) (range curvedLoop ×ˢ Icc (-w) w)
      (Metric.sphere 0 (27 / 5) ×ˢ Icc (-w) w) := by
  rw [range_curvedLoop, ← range_mirrored_one]
  refine isHalfLoop_slideFamily.isIsotopicIn_mirrored hw hw1
    (fun u _ => strictMonoOn_re_slideFamily u) (fun u hu t ht => (im_slideFamily_neg hu ht).ne)
    (fun u hu t ht => deriv_slideFamily_ne_zero hu ht) fun u hu t ht => ?_
  obtain ⟨h1, h2, h3⟩ := norm_slideFamily hu ht
  obtain ⟨h4, h5, h6⟩ := norm_conj_slideFamily hu ht
  exact ⟨hW _ h1 h2 h3, hW _ h4 h5 h6⟩

/-! ### The curve in the coordinates of the tube -/

/-- The part of the curve of a slide in the tube: a cap, a parallel of the circle and a cup. -/
def slideArc (σ : ℝ) : ℝ × ℝ :=
  if σ ≤ 1 / 2 then
    (-1 / 8 + arcHeight (8 * σ) / 8, 1 - smoothStep (1 / 3) (2 / 3) (8 * σ) / 2)
  else (-7 / 8 - arcHeight (8 * (1 - σ)) / 8, 1 - smoothStep (1 / 3) (2 / 3) (8 * (1 - σ)) / 2)

/-- In the coordinates of the tube, the cap is the lower half of the curve from the parameter `0`
on. -/
theorem curvedTube_cap {τ : ℝ} (h : 0 ≤ τ) :
    curvedTube (-1 / 8 + arcHeight τ / 8, 1 - smoothStep (1 / 3) (2 / 3) τ / 2) = slideHalf τ := by
  have h1 : -(-1 / 8 + arcHeight τ / 8) = capAngle τ := by
    rw [capAngle]
    ring
  have h2 : slideRadius (-1 / 8 + arcHeight τ / 8, 1 - smoothStep (1 / 3) (2 / 3) τ / 2) =
      capRadius τ := by
    rw [slideRadius, ← capRadius]
    rcases le_or_gt τ 1 with h3 | h3
    · rw [slideWidth_of_nonneg]
      · ring
      · have h4 := re_curve_capAngle_nonneg ⟨h, h3⟩
        rwa [← h1, curve_neg, Complex.conj_re] at h4
    · rw [capRadius_of_ge (by linarith)]
      ring
  rw [curvedTube, h2, h1, slideHalf]

/-- For the parameters `τ / 14` the closed curve runs along its lower half. -/
theorem curvedLoop_left {τ : ℝ} (h : τ ∈ Icc (-3 : ℝ) 4) (k : ℤ) :
    curvedLoop (τ / 14 + k) = slideHalf τ := by
  have ht : (τ + 3) / 7 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [curvedLoop, show τ / 14 + (k : ℝ) + 3 / 14 = (τ + 3) / 7 / 2 + k by ring,
    isHalfLoop_slideFamily.mirrored_left ht, slideFamily_zero]
  ring_nf

/-- For the parameters `4 / 7 - τ / 14` the closed curve runs along the mirror image of its lower
half. -/
theorem curvedLoop_right {τ : ℝ} (h : τ ∈ Icc (-3 : ℝ) 4) :
    curvedLoop (4 / 7 - τ / 14) = (starRingEnd ℂ) (slideHalf τ) := by
  have ht : (4 - τ) / 7 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
  have h1 := isHalfLoop_slideFamily.mirrored_right ht 0 0
  rw [Int.cast_zero, add_zero] at h1
  rw [curvedLoop, show 4 / 7 - τ / 14 + 3 / 14 = ((4 - τ) / 7 + 1) / 2 by ring, h1,
    slideFamily_zero]
  ring_nf

/-- One part of the closed curve runs in the tube: a cap, a parallel of the circle and a cup. -/
theorem curvedLoop_arc {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1) :
    curvedLoop (4 * σ / 7) = curvedTube (slideArc σ) := by
  rw [slideArc]
  split_ifs with h1
  · rw [curvedTube_cap (by linarith [h.1]), ← curvedLoop_left ⟨by linarith [h.1], by linarith⟩ 0]
    push_cast
    ring_nf
  · have h2 : 8 * (1 - σ) ∈ Icc (-3 : ℝ) 4 := ⟨by linarith [h.2], by linarith⟩
    have h3 := curvedTube_cap (τ := 8 * (1 - σ)) (by linarith [h.2])
    have h4 := curvedTube_add_one (-7 / 8 - arcHeight (8 * (1 - σ)) / 8)
      (1 - smoothStep (1 / 3) (2 / 3) (8 * (1 - σ)) / 2)
    rw [← h4, show -7 / 8 - arcHeight (8 * (1 - σ)) / 8 + 1 =
      -(-1 / 8 + arcHeight (8 * (1 - σ)) / 8) by ring, curvedTube_neg, h3, ← curvedLoop_right h2]
    ring_nf

/-- The other part of the closed curve runs along the circle round the left hole. -/
theorem curvedLoop_strand {σ : ℝ} (h : σ ∈ Icc (1 : ℝ) (7 / 4)) :
    curvedLoop (4 * σ / 7) = curvedStrand (σ - 7 / 8) := by
  rcases le_or_gt σ (11 / 8) with h1 | h1
  · have h2 : 8 * (1 - σ) ∈ Icc (-3 : ℝ) 4 := ⟨by linarith, by linarith [h.1]⟩
    have h3 := curvedLoop_right h2
    rw [slideHalf_of_le (by linarith [h.1]), ← pencil_conj, map_mul, Complex.conj_ofReal,
      ← curve_neg] at h3
    rw [curvedStrand, show 4 * σ / 7 = 4 / 7 - 8 * (1 - σ) / 14 by ring, h3]
    ring_nf
  · have h2 : 8 * σ - 14 ∈ Icc (-3 : ℝ) 4 := ⟨by linarith, by linarith [h.2]⟩
    have h3 := curvedLoop_left h2 1
    have h4 := periodic_curve (-(σ - 7 / 8))
    rw [slideHalf_of_le (by linarith [h.2]), show (1 - (8 * σ - 14)) / 8 = -(σ - 7 / 8) + 1 by ring,
      h4] at h3
    rw [curvedStrand, ← h3]
    push_cast
    ring_nf

end FurtherNotions.KirbySlide

end

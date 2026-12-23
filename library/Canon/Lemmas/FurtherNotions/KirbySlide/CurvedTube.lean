/-
Coordinates round one circle of a slide in which the strands of the slide are straight.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Pencil
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The tube of a slide

In a pencil of disjoint circles one circle surrounds the right hole of a disc with two holes, and
another one the left hole.  Near the first circle there are coordinates `(s, x)`, of period `1` in
`s`, in which it is the line `x = 1 / 2` and a half of the second circle lies on the line `x = 1`.

## Main definitions and results

* `FurtherNotions.KirbySlide.curvedTube`: the coordinates near the first circle.
* `FurtherNotions.KirbySlide.curvedStrand`: the second circle.
* `FurtherNotions.KirbySlide.hasDerivAt_curvedTube`: the coordinates are positively oriented.
* `FurtherNotions.KirbySlide.curvedTube_one`: the strand runs along the tube.
-/

open Set Function TopologicalSpace Skein.CircleBand RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

/-! ### The radii -/

/-- A smooth increasing function with values between `2 / 5` and `5 / 2` that takes the values
`1 / 2`, `1` and `2` at `1 / 2`, `3 / 4` and `1`. -/
def slideLevel (x : ℝ) : ℝ :=
  (5 * 2 ^ (12 * x - 9) + 2) / (2 * 2 ^ (12 * x - 9) + 5)

/-- The level has a positive derivative everywhere. -/
theorem hasDerivAt_slideLevel (x : ℝ) : ∃ d > 0, HasDerivAt slideLevel d x := by
  have h0 : HasDerivAt (fun x : ℝ => 12 * x - 9) 12 x := by
    simpa using ((hasDerivAt_id' x).const_mul 12).sub_const 9
  have h1 := h0.const_rpow (a := 2) two_pos
  have hE : (0 : ℝ) < 2 ^ (12 * x - 9) := by positivity
  have h2 := ((h1.const_mul 5).add_const 2).div ((h1.const_mul 2).add_const 5) (by positivity)
  refine ⟨_, ?_, h2⟩
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine div_pos ?_ (by positivity)
  have : 0 < 21 * (Real.log 2 * 12 * 2 ^ (12 * x - 9)) := by positivity
  linarith

/-- The level is a smooth function. -/
theorem contDiff_slideLevel : ContDiff ℝ ∞ slideLevel := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => (2 : ℝ) ^ (12 * x - 9) :=
    contDiff_const.rpow ((contDiff_const.mul contDiff_id).sub contDiff_const) fun x => two_ne_zero
  exact ((contDiff_const.mul h1).add contDiff_const).div ((contDiff_const.mul h1).add
    contDiff_const) fun x => by positivity

/-- The level is strictly increasing. -/
theorem strictMono_slideLevel : StrictMono slideLevel := by
  refine strictMono_of_deriv_pos fun x => ?_
  obtain ⟨d, hd, h⟩ := hasDerivAt_slideLevel x
  rwa [h.deriv]

/-- The level of `1 / 2` is `1 / 2`. -/
theorem slideLevel_half : slideLevel (1 / 2) = 1 / 2 := by
  rw [slideLevel, show (12 : ℝ) * (1 / 2) - 9 = -(3 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
    Real.rpow_natCast]
  norm_num

/-- The level of `3 / 4` is `1`. -/
theorem slideLevel_three_quarters : slideLevel (3 / 4) = 1 := by
  rw [slideLevel, show (12 : ℝ) * (3 / 4) - 9 = 0 by norm_num, Real.rpow_zero]
  norm_num

/-- The level of `1` is `2`. -/
theorem slideLevel_one : slideLevel 1 = 2 := by
  rw [slideLevel, show (12 : ℝ) * 1 - 9 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- All levels lie between `2 / 5` and `5 / 2`. -/
theorem slideLevel_mem (x : ℝ) : slideLevel x ∈ Ioo (2 / 5 : ℝ) (5 / 2) := by
  have hE : (0 : ℝ) < 2 ^ (12 * x - 9) := by positivity
  constructor
  · rw [slideLevel, lt_div_iff₀ (by positivity)]
    linarith
  · rw [slideLevel, div_lt_iff₀ (by positivity)]
    linarith

/-- The width of the tube over the angle `s`: the full width in the half circle round `0`, and a
small one near the opposite point. -/
def slideWidth (s : ℝ) : ℝ :=
  1 / 30 + 29 / 30 * smoothStep (-3 / 4) 0 (curve s).re

/-- The width is positive and at most `1`. -/
theorem slideWidth_mem (s : ℝ) : 0 < slideWidth s ∧ slideWidth s ≤ 1 := by
  have h1 := smoothStep_nonneg (-3 / 4) 0 (curve s).re
  have h2 := smoothStep_le_one (-3 / 4) 0 (curve s).re
  constructor <;> rw [slideWidth] <;> linarith

/-- The width depends smoothly on the angle. -/
theorem contDiff_slideWidth : ContDiff ℝ ∞ slideWidth :=
  contDiff_const.add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
    (Complex.reCLM.contDiff.comp contDiff_curve)))

/-- Over the right half of the unit circle the width is `1`. -/
theorem slideWidth_of_nonneg {s : ℝ} (h : 0 ≤ (curve s).re) : slideWidth s = 1 := by
  rw [slideWidth, smoothStep_of_ge (by norm_num) h]
  norm_num

/-- Over the points of the unit circle with real part at most `-3 / 4` the width is `1 / 30`. -/
theorem slideWidth_of_le {s : ℝ} (h : (curve s).re ≤ -3 / 4) : slideWidth s = 1 / 30 := by
  rw [slideWidth, smoothStep_of_le (by norm_num) h]
  norm_num

/-- The radius of a point of the tube. -/
def slideRadius (p : ℝ × ℝ) : ℝ :=
  1 / 2 + slideWidth p.1 * (slideLevel p.2 - 1 / 2)

/-- The radius is a smooth function of the two coordinates. -/
theorem contDiff_slideRadius : ContDiff ℝ ∞ slideRadius :=
  contDiff_const.add ((contDiff_slideWidth.comp contDiff_fst).mul
    ((contDiff_slideLevel.comp contDiff_snd).sub contDiff_const))

/-- All radii lie between `2 / 5` and `5 / 2`. -/
theorem slideRadius_mem (p : ℝ × ℝ) : slideRadius p ∈ Ioo (2 / 5 : ℝ) (5 / 2) := by
  have h1 := slideWidth_mem p.1
  have h2 := slideLevel_mem p.2
  constructor <;> rw [slideRadius] <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The tube -/

/-- The unit circle run through backwards is its complex conjugate. -/
theorem curve_neg (s : ℝ) : curve (-s) = (starRingEnd ℂ) (curve s) := by
  apply Complex.ext
  · rw [Complex.conj_re, curve_re, curve_re, mul_neg, Real.cos_neg]
  · rw [Complex.conj_im, curve_im, curve_im, mul_neg, Real.sin_neg]

/-- Coordinates `(s, x)` round the circle of a slide. -/
def curvedTube (p : ℝ × ℝ) : ℂ :=
  pencil (slideRadius p * curve (-p.1))

/-- The Möbius map is smooth away from its pole `-1`. -/
theorem contDiffAt_pencil {ζ : ℂ} (h : 1 + ζ ≠ 0) : ContDiffAt ℝ ∞ pencil ζ :=
  contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).mul
    ((contDiffAt_const.add contDiffAt_id).inv h))

/-- The tube avoids the pole of the Möbius map. -/
theorem one_add_slideRadius_ne_zero (p : ℝ × ℝ) : 1 + (slideRadius p : ℂ) * curve (-p.1) ≠ 0 := by
  have h2 := slideRadius_mem p
  have hn := norm_mul_curve (r := slideRadius p) (by linarith [h2.1]) (-p.1)
  rcases le_or_gt (curve p.1).re (-3 / 4) with h | h
  · refine one_add_ne_zero ?_
    have h3 := slideLevel_mem p.2
    rw [hn, slideRadius, slideWidth_of_le h]
    refine ne_of_lt ?_
    linarith [h3.2]
  · intro h0
    have h1 := congrArg Complex.re h0
    rw [curve_neg] at h1
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.conj_re,
      Complex.zero_re] at h1
    have h3 : slideRadius p = 1 := by
      by_contra h3
      exact one_add_ne_zero (by rwa [hn]) h0
    rw [h3] at h1
    linarith

/-- The coordinates of the tube are smooth. -/
theorem contDiff_curvedTube : ContDiff ℝ ∞ curvedTube := contDiff_iff_contDiffAt.2 fun p =>
  (contDiffAt_pencil (one_add_slideRadius_ne_zero p)).comp p
    ((Complex.ofRealCLM.contDiff.comp contDiff_slideRadius).mul
    (contDiff_curve.comp contDiff_fst.neg)).contDiffAt

/-- The coordinates of the tube have the period `1` in the first variable. -/
theorem curvedTube_add_one (s x : ℝ) : curvedTube (s + 1, x) = curvedTube (s, x) := by
  have h : curve (-(s + 1)) = curve (-s) := by
    rw [curve_neg, curve_neg, periodic_curve s]
  simp only [curvedTube, slideRadius, slideWidth, h, periodic_curve s]

/-- The tube is symmetric about the real axis. -/
theorem curvedTube_neg (s x : ℝ) : curvedTube (-s, x) = (starRingEnd ℂ) (curvedTube (s, x)) := by
  have h : slideRadius (-s, x) = slideRadius (s, x) := by
    simp only [slideRadius, slideWidth, curve_neg, Complex.conj_re]
  rw [curvedTube, curvedTube, ← pencil_conj, map_mul, Complex.conj_ofReal, h]
  simp only [curve_neg]

/-- Polar coordinates. -/
theorem mul_curve_inj {r r' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : (r : ℂ) * curve s = r' * curve s') : r = r' ∧ ∃ k : ℤ, s' = s + k := by
  have h1 := congrArg norm h
  rw [norm_mul_curve hr.le, norm_mul_curve hr'.le] at h1
  subst h1
  exact ⟨rfl, curve_eq_imp (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)⟩

/-- Two pairs of coordinates describe the same point only if they agree up to an integer in the
first variable. -/
theorem curvedTube_inj {p p' : ℝ × ℝ} (h : curvedTube p = curvedTube p') :
    p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k := by
  obtain ⟨h1, k, hk⟩ := mul_curve_inj (by linarith [(slideRadius_mem p).1])
    (by linarith [(slideRadius_mem p').1])
    (pencil_inj (one_add_slideRadius_ne_zero p) (one_add_slideRadius_ne_zero p') h)
  have h2 : p'.1 = p.1 + ((-k : ℤ) : ℝ) := by
    push_cast
    linarith
  refine ⟨strictMono_slideLevel.injective ?_, -k, h2⟩
  have h3 : slideWidth p'.1 = slideWidth p.1 := by
    rw [h2, slideWidth, slideWidth, curve_add_intCast]
  rw [slideRadius, slideRadius, h3] at h1
  exact sub_left_injective (mul_left_cancel₀ (slideWidth_mem p.1).1.ne' (add_left_cancel h1))

/-- The tube lies in the open disc with two holes. -/
theorem curvedTube_mem_wideDisc (p : ℝ × ℝ) : curvedTube p ∈ wideDisc 0 := by
  have h0 := one_add_slideRadius_ne_zero p
  obtain ⟨h1, h2⟩ := slideRadius_mem p
  have key := norm_pencil_add_sq h0
  have hpos := one_add_pos h0
  have hre : ((slideRadius p : ℂ) * curve (-p.1)).re = slideRadius p * (curve p.1).re := by
    rw [Complex.re_ofReal_mul, curve_neg, Complex.conj_re]
  rw [norm_mul_curve (by linarith), hre] at key hpos
  have hC : -1 ≤ (curve p.1).re := by
    have := curve_re_sq_add_im_sq p.1
    nlinarith
  have hx : -slideRadius p ≤ slideRadius p * (curve p.1).re := by nlinarith
  have k0 := key 0
  have k3 := key 3
  have k3' := key (-3)
  rw [Complex.ofReal_zero, add_zero] at k0
  rw [Complex.ofReal_neg, ← sub_eq_add_neg] at k3'
  have hlt : ∀ {a b D : ℝ}, 0 ≤ b → 0 < D → a ^ 2 * D < b ^ 2 * D → a < b := fun hb hD h =>
    lt_of_pow_lt_pow_left₀ 2 hb (lt_of_mul_lt_mul_right h hD.le)
  refine ⟨?_, ?_, ?_⟩
  · refine hlt (by norm_num) hpos (show _ < _ from ?_)
    rw [curvedTube, k0]
    rcases le_or_gt (curve p.1).re (-3 / 4) with h | h
    · have h3 : slideRadius p < 17 / 30 := by
        rw [slideRadius, slideWidth_of_le h]
        linarith [(slideLevel_mem p.2).2]
      nlinarith [sq_nonneg (17 / 30 - slideRadius p)]
    · nlinarith [sq_nonneg (1 - slideRadius p)]
  · refine hlt (norm_nonneg _) hpos (show _ < _ from ?_)
    rw [curvedTube]
    push_cast at k3
    rw [k3]
    nlinarith
  · refine hlt (norm_nonneg _) hpos (show _ < _ from ?_)
    rw [curvedTube]
    push_cast at k3'
    rw [k3']
    nlinarith [sq_nonneg (slideRadius p - 2 / 5)]

/-- The distance of the tube from the centre of the right hole. -/
theorem norm_curvedTube_sub_three (p : ℝ × ℝ) :
    (p.2 < 1 / 2 → ‖curvedTube p - 3‖ < 12 / 5) ∧ (p.2 ≤ 1 / 2 → ‖curvedTube p - 3‖ ≤ 12 / 5) := by
  have h0 := one_add_slideRadius_ne_zero p
  have hr := (slideRadius_mem p).1
  have hpos := one_add_pos h0
  have key := norm_pencil_add_sq h0 (-3)
  rw [Complex.ofReal_neg, ← sub_eq_add_neg] at key
  push_cast at key
  rw [norm_mul_curve (by linarith)] at key hpos
  have hw := (slideWidth_mem p.1).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (strictMono_slideLevel h).trans_eq slideLevel_half
    have h2 : slideRadius p < 1 / 2 := by
      rw [slideRadius]
      nlinarith
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (lt_of_mul_lt_mul_right ?_ hpos.le)
    rw [curvedTube, key]
    nlinarith
  · have h1 := (strictMono_slideLevel.monotone h).trans_eq slideLevel_half
    have h2 : slideRadius p ≤ 1 / 2 := by
      rw [slideRadius]
      nlinarith
    refine le_of_sq_le_sq (le_of_mul_le_mul_right ?_ hpos) (by norm_num)
    rw [curvedTube, key]
    nlinarith

/-- The derivative of the unit circle run through backwards. -/
theorem hasDerivAt_curve_neg (s : ℝ) :
    HasDerivAt (fun s => curve (-s)) (-(curve (-s) * (2 * Real.pi * Complex.I))) s := by
  have h := (hasDerivAt_curve (-s)).scomp s (hasDerivAt_neg s)
  rwa [neg_one_smul] at h

/-- The partial derivatives of the tube are linearly independent, and the second one lies to the
left of the first one. -/
theorem hasDerivAt_curvedTube (s x : ℝ) : ∃ v w : ℂ,
    HasDerivAt (fun s => curvedTube (s, x)) v s ∧ HasDerivAt (fun x => curvedTube (s, x)) w x ∧
      0 < ((starRingEnd ℂ) v * w).im := by
  have h0 := one_add_slideRadius_ne_zero (s, x)
  have hP := hasDerivAt_pencil h0
  set P := -(18 / 5) / (1 + (slideRadius (s, x) : ℂ) * curve (-(s, x).1)) ^ 2
  have hP0 : P ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 h0)
  have hr : DifferentiableAt ℝ (fun s => slideRadius (s, x)) s :=
    (contDiff_slideRadius.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_slideLevel x
  have hx : HasDerivAt (fun x => slideRadius (s, x)) (slideWidth s * d) x :=
    ((hd'.sub_const (1 / 2)).const_mul (slideWidth s)).const_add (1 / 2)
  refine ⟨_, _, hP.comp_of_eq s (hr.hasDerivAt.ofReal_comp.mul (hasDerivAt_curve_neg s)) rfl,
    hP.comp_of_eq x (hx.ofReal_comp.mul_const (curve (-s))) rfl, ?_⟩
  have hc : (starRingEnd ℂ) (curve (-s)) * curve (-s) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, norm_curve, one_pow,
      Complex.ofReal_one]
  have hPP := Complex.normSq_eq_conj_mul_self (z := P)
  set D := deriv (fun s => slideRadius (s, x)) s
  have e : (starRingEnd ℂ) (P * ((D : ℂ) * curve (-s) +
      (slideRadius (s, x) : ℂ) * -(curve (-s) * (2 * Real.pi * Complex.I)))) *
      (P * (((slideWidth s * d : ℝ) : ℂ) * curve (-s))) =
      ((Complex.normSq P * (slideWidth s * d) : ℝ) : ℂ) *
        ((D : ℂ) + ((slideRadius (s, x) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    rw [hPP]
    linear_combination ((starRingEnd ℂ) P * P * (slideWidth s * d) *
      (D + slideRadius (s, x) * (2 * Real.pi) * Complex.I)) * hc
  have h1 := (slideWidth_mem s).1
  have h2 := (slideRadius_mem (s, x)).1
  have h3 := Complex.normSq_pos.2 hP0
  have h4 : ((((Complex.normSq P * (slideWidth s * d) : ℝ) : ℂ) *
        ((D : ℂ) + ((slideRadius (s, x) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))).im =
      Complex.normSq P * (slideWidth s * d) * (slideRadius (s, x) * (2 * Real.pi)) := by
    rw [Complex.im_ofReal_mul]
    simp
  refine lt_of_lt_of_eq ?_ ((congrArg Complex.im e).trans h4).symm
  have h5 : 0 < slideRadius (s, x) := by linarith
  have := Real.pi_pos
  positivity

/-- The coordinates of the tube are an immersion. -/
theorem injective_fderiv_curvedTube (p : ℝ × ℝ) : Injective (fderiv ℝ curvedTube p) := by
  obtain ⟨v, w, hv, hw, h⟩ := hasDerivAt_curvedTube p.1 p.2
  refine injective_fderiv_of_hasDerivAt (contDiff_curvedTube.differentiable (by simp) _) hv hw
    fun a b e => ?_
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2 h
  have h1 : b * (v.re * w.im - v.im * w.re) = 0 := by linear_combination v.re * e2 - v.im * e1
  have h2 : a * (v.re * w.im - v.im * w.re) = 0 := by linear_combination w.im * e1 - w.re * e2
  have h3 : v.re * w.im - v.im * w.re ≠ 0 := by linarith
  exact ⟨(mul_eq_zero.1 h2).resolve_right h3, (mul_eq_zero.1 h1).resolve_right h3⟩

/-! ### The other strand -/

/-- The circle of radius `12 / 5` round the left hole; on its right half it runs along the tube. -/
def curvedStrand (s : ℝ) : ℂ :=
  pencil ((2 : ℝ) * curve (-s))

/-- The circle of radius `2` round the origin avoids the pole of the Möbius map. -/
theorem one_add_two_ne_zero (s : ℝ) : 1 + ((2 : ℝ) : ℂ) * curve s ≠ 0 :=
  one_add_ne_zero (by rw [norm_mul_curve zero_le_two]; norm_num)

/-- The second circle is a smooth curve. -/
theorem contDiff_curvedStrand : ContDiff ℝ ∞ curvedStrand := contDiff_iff_contDiffAt.2 fun s =>
  (contDiffAt_pencil (one_add_two_ne_zero (-s))).comp s
    (contDiff_const.mul (contDiff_curve.comp contDiff_neg)).contDiffAt

/-- The second circle has the period `1`. -/
theorem periodic_curvedStrand : Periodic curvedStrand 1 := fun s => by
  rw [curvedStrand, curvedStrand, curve_neg, curve_neg, periodic_curve s]

/-- The second circle runs through each of its points once in a period. -/
theorem curvedStrand_inj {s s' : ℝ} (h : curvedStrand s = curvedStrand s') :
    ∃ k : ℤ, s' = s + k := by
  obtain ⟨-, k, hk⟩ := mul_curve_inj two_pos two_pos
    (pencil_inj (one_add_two_ne_zero _) (one_add_two_ne_zero _) h)
  exact ⟨-k, by push_cast; linarith⟩

/-- The Möbius map carries a circle run through with nonzero speed to a curve of nonzero speed. -/
theorem deriv_pencil_ne_zero {r a' τ : ℝ} {a : ℝ → ℝ} (hr : r ≠ 0)
    (h : 1 + (r : ℂ) * curve (a τ) ≠ 0) (ha : HasDerivAt a a' τ) (ha' : a' ≠ 0) :
    deriv (fun τ => pencil (r * curve (a τ))) τ ≠ 0 := by
  have h1 := (hasDerivAt_pencil h).comp_of_eq τ
    (((hasDerivAt_curve (a τ)).scomp τ ha).const_mul (r : ℂ)) rfl
  rw [show deriv (fun τ => pencil (r * curve (a τ))) τ = _ from h1.deriv]
  refine mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 h))
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hr) (smul_ne_zero ha' (mul_ne_zero
      (norm_ne_zero_iff.1 (by rw [norm_curve]; exact one_ne_zero)) ?_)))
  simp [Real.pi_ne_zero]

/-- The second circle has nonzero speed everywhere. -/
theorem deriv_curvedStrand_ne_zero (s : ℝ) : deriv curvedStrand s ≠ 0 :=
  deriv_pencil_ne_zero two_ne_zero (one_add_two_ne_zero (-s)) (hasDerivAt_neg s) (by norm_num)

/-- The second circle is the circle of radius `12 / 5` about `-3`. -/
theorem range_curvedStrand : range curvedStrand = Metric.sphere (-3) (12 / 5) := by
  have h := range_pencil (r := 2) (R := 12 / 5) (c := -3) two_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [Complex.ofReal_neg] at h
  refine Eq.trans ?_ h
  exact neg_surjective.range_comp fun s => pencil ((2 : ℝ) * curve s)

/-- The second circle lies in the disc with two holes. -/
theorem curvedStrand_mem_wideDisc (s : ℝ) : curvedStrand s ∈ wideDisc 0 := by
  have h : curvedStrand s ∈ Metric.sphere (-3) (12 / 5) := range_curvedStrand ▸ mem_range_self s
  rw [mem_sphere_iff_norm, sub_neg_eq_add] at h
  have h1 := norm_sub_le (curvedStrand s + 3) 3
  have h2 := norm_sub_le (curvedStrand s + 3) (curvedStrand s - 3)
  rw [add_sub_cancel_right, Complex.norm_ofNat] at h1
  rw [show curvedStrand s + 3 - (curvedStrand s - 3) = 6 by ring, Complex.norm_ofNat] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Over the right half of the unit circle the line `x = 1` of the tube is the second circle. -/
theorem curvedTube_one {s : ℝ} (h : 0 ≤ (curve s).re) : curvedTube (s, 1) = curvedStrand s := by
  have h1 : slideRadius (s, 1) = 2 := by
    rw [slideRadius, slideWidth_of_nonneg h, slideLevel_one]
    norm_num
  rw [curvedTube, h1, curvedStrand]

/-- The line `x = 1 / 2` of the tube is the image of the circle of radius `1 / 2` round the origin.
-/
theorem curvedTube_half (s : ℝ) : curvedTube (s, 1 / 2) = pencil ((1 / 2 : ℝ) * curve (-s)) := by
  have h1 : slideRadius (s, 1 / 2) = 1 / 2 := by
    rw [slideRadius, slideLevel_half, sub_self, mul_zero, add_zero]
  rw [curvedTube, h1]

/-- The strand meets the tube only where it runs along it. -/
theorem one_le_of_curvedTube_eq {p : ℝ × ℝ} {s : ℝ} (h : curvedTube p = curvedStrand s) :
    1 ≤ p.2 ∧ ∃ k : ℤ, p.1 = s + k := by
  obtain ⟨h1, k, hk⟩ := mul_curve_inj (by linarith [(slideRadius_mem p).1]) two_pos
    (pencil_inj (one_add_slideRadius_ne_zero p) (one_add_two_ne_zero _) h)
  refine ⟨strictMono_slideLevel.le_iff_le.1 ?_, k, by linarith⟩
  obtain ⟨h2, h3⟩ := slideWidth_mem p.1
  rw [slideRadius] at h1
  rw [slideLevel_one]
  nlinarith

end FurtherNotions.KirbySlide

end

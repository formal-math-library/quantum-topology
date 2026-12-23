/-
Two functions on the torus.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.TietzeExtension

/-!
# Two functions on the torus

The function `3 - 2 cos s - 2 cos t` of the torus has its minimum `-1` at the origin, and its levels
below `3` are ovals round it.

## Main definitions

* `FurtherProofs.DiscClosure.bowl`: this function.
* `FurtherProofs.DiscClosure.cut`: the difference `3 - 2 cos s - 2 cos t - sin s`.
* `FurtherProofs.DiscClosure.oval`: the ovals.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

/-- The function `3 - 2 cos s - 2 cos t` of the torus. -/
def bowl (y : Circle × Circle) : ℝ := 3 - 2 * (y.1 : ℂ).re - 2 * (y.2 : ℂ).re

/-- The point of the torus with the given angles. -/
def torusPoint (p : ℝ × ℝ) : Circle × Circle := (Circle.exp p.1, Circle.exp p.2)

/-- Every point of the torus has angles. -/
theorem exists_torusPoint (y : Circle × Circle) : ∃ p, torusPoint p = y :=
  ⟨((y.1 : ℂ).arg, (y.2 : ℂ).arg), Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩

/-- The point of the torus depends smoothly on its angles. -/
theorem contMDiff_torusPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusPoint :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

/-- The real part of the point with the angle `t`. -/
theorem re_circleExp (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the point with the angle `t`. -/
theorem im_circleExp (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The function of the torus in angles. -/
theorem bowl_torusPoint (p : ℝ × ℝ) :
    bowl (torusPoint p) = 3 - 2 * Real.cos p.1 - 2 * Real.cos p.2 := by
  rw [bowl, torusPoint, re_circleExp, re_circleExp]

/-- The real part is smooth on the circle. -/
theorem contMDiff_re : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).re :=
  Complex.reCLM.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The imaginary part is smooth on the circle. -/
theorem contMDiff_im : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).im :=
  Complex.imCLM.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The function of the torus is smooth. -/
theorem contMDiff_bowl : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ bowl :=
  (contMDiff_const.sub (contMDiff_const.mul (contMDiff_re.comp contMDiff_fst))).sub
    (contMDiff_const.mul (contMDiff_re.comp contMDiff_snd))

/-- The greatest value of the function of the torus. -/
theorem bowl_le (y : Circle × Circle) : bowl y ≤ 7 := by
  obtain ⟨p, rfl⟩ := exists_torusPoint y
  rw [bowl_torusPoint]
  linarith [Real.neg_one_le_cos p.1, Real.neg_one_le_cos p.2]

/-- The derivative of the function of the torus. -/
theorem hasFDerivAt_bowl (p : ℝ × ℝ) : HasFDerivAt (fun p => bowl (torusPoint p))
    ((2 * Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).cos).const_mul 2
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).cos).const_mul 2
  have h3 := ((hasFDerivAt_const (3 : ℝ) p).sub h1).sub h2
  refine (h3.congr_of_eventuallyEq (.of_forall bowl_torusPoint)).congr_fderiv ?_
  ext <;> simp

/-- The function on the torus that is positive inside of the piece. -/
def cut (y : Circle × Circle) : ℝ := bowl y - (y.1 : ℂ).im

/-- The function `cut` is smooth. -/
theorem contMDiff_cut : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ cut :=
  contMDiff_bowl.sub (contMDiff_im.comp contMDiff_fst)

/-- The function `cut` in angles. -/
theorem cut_torusPoint (p : ℝ × ℝ) :
    cut (torusPoint p) = 3 - 2 * Real.cos p.1 - 2 * Real.cos p.2 - Real.sin p.1 := by
  rw [cut, bowl_torusPoint, torusPoint, im_circleExp]

/-- The derivative of the function `cut`. -/
theorem hasFDerivAt_cut (p : ℝ × ℝ) : HasFDerivAt (fun p => cut (torusPoint p))
    ((2 * Real.sin p.1 - Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := (hasFDerivAt_bowl p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sin
  refine (h1.congr_of_eventuallyEq (.of_forall fun p => ?_)).congr_fderiv ?_
  · rw [cut_torusPoint, Pi.sub_apply, bowl_torusPoint]
  · ext <;> simp

/-- The part of the circle up to a real part is an arc. -/
theorem isPreconnected_re_le (r : ℝ) : IsPreconnected {z : Circle | (z : ℂ).re ≤ r} := by
  refine isPreconnected_of_forall (Circle.exp Real.pi) fun z hz => ?_
  obtain ⟨σ, hσ, h1⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Circle.exp (σ * Real.arccos (z : ℂ).re) = z := by
    rcases le_or_gt 0 (z : ℂ).im with h | h
    · refine ⟨1, .inl rfl, ?_⟩
      conv_rhs => rw [← Circle.exp_arg z, Complex.arg_of_im_nonneg_of_ne_zero h z.coe_ne_zero,
        Circle.norm_coe, div_one]
      rw [one_mul]
    · refine ⟨-1, .inr rfl, ?_⟩
      conv_rhs => rw [← Circle.exp_arg z, Complex.arg_of_im_neg h, Circle.norm_coe, div_one]
      rw [neg_one_mul]
  have h2 : -1 ≤ (z : ℂ).re :=
    (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))).1
  have h3 : (z : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe z)
  refine ⟨(fun u => Circle.exp (σ * Real.arccos u)) '' Icc (-1) (z : ℂ).re, ?_,
    ⟨-1, left_mem_Icc.2 h2, ?_⟩, ⟨_, right_mem_Icc.2 h2, h1⟩, isPreconnected_Icc.image _
      (Circle.exp.continuous.comp (continuous_const.mul Real.continuous_arccos)).continuousOn⟩
  · rintro _ ⟨u, hu, rfl⟩
    have h4 : Real.cos (σ * Real.arccos u) = u := by
      rcases hσ with rfl | rfl
      · rw [one_mul, Real.cos_arccos hu.1 (hu.2.trans h3)]
      · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos hu.1 (hu.2.trans h3)]
    change (Circle.exp _ : ℂ).re ≤ r
    rw [re_circleExp, h4]
    exact hu.2.trans hz
  · simp only [Real.arccos_neg_one]
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · refine Circle.ext ?_
      rw [neg_one_mul, Circle.coe_exp, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num

/-- The part of the circle from a real part on is an arc. -/
theorem isPreconnected_le_re (r : ℝ) : IsPreconnected {z : Circle | r ≤ (z : ℂ).re} := by
  have h := (isPreconnected_re_le (-r)).image (fun z : Circle => -z) continuous_neg.continuousOn
  convert h using 1
  ext z
  rw [image_neg_eq_neg, Set.mem_neg, mem_ofPred, mem_ofPred, Circle.coe_neg, Complex.neg_re,
    neg_le_neg_iff]

/-! ### The curve that bounds the piece -/

/-- The real part of the second coordinate on the curve `cut = 0`. -/
def rimHeight (u : ℝ) : ℝ := (3 - 2 * √(1 - u ^ 2) - u) / 2

/-- The point of the curve `cut = 0` at the level `u`, in the upper or the lower half. -/
def rim (σ u : ℝ) : Circle × Circle :=
  torusPoint (Real.arcsin u, σ * Real.arccos (rimHeight u))

/-- The number `rimHeight u` is the real part of a point of the circle. -/
theorem rimHeight_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : rimHeight u ∈ Icc (-1 : ℝ) 1 := by
  have h1 := Real.sqrt_nonneg (1 - u ^ 2)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2])
  rw [rimHeight]
  constructor <;> nlinarith [hu.1, hu.2]

/-- The coordinates of a point of the circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

/-- The point `rim σ u` lies on the curve `cut = 0`, at the level `u`. -/
theorem bowl_rim {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    bowl (rim σ u) = u ∧ cut (rim σ u) = 0 ∧ 0 ≤ σ * ((rim σ u).2 : ℂ).im := by
  have h1 := rimHeight_mem hu
  have h2 : Real.cos (σ * Real.arccos (rimHeight u)) = rimHeight u := by
    rcases hσ with rfl | rfl
    · rw [one_mul, Real.cos_arccos h1.1 h1.2]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos h1.1 h1.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [rim, bowl_torusPoint, Real.cos_arcsin, h2, rimHeight]
    ring
  · rw [rim, cut_torusPoint, Real.cos_arcsin, h2, rimHeight,
      Real.sin_arcsin (by linarith [hu.1]) hu.2]
    ring
  · change 0 ≤ σ * (Circle.exp (σ * Real.arccos (rimHeight u)) : ℂ).im
    rw [im_circleExp]
    have h3 : 0 ≤ Real.sin (Real.arccos (rimHeight u)) := by
      rw [Real.sin_arccos]
      exact Real.sqrt_nonneg _
    rcases hσ with rfl | rfl
    · rwa [one_mul, one_mul]
    · rwa [neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg]

/-- The curve `cut = 0` has one point at each level in each half. -/
theorem rim_bowl {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : Circle × Circle} (hc : cut y = 0)
    (hb : 0 ≤ bowl y) (hy : 0 ≤ σ * (y.2 : ℂ).im) : bowl y ≤ 1 ∧ rim σ (bowl y) = y := by
  have h1 : bowl y = (y.1 : ℂ).im := sub_eq_zero.1 hc
  have h2 := re_sq_add_im_sq y.1
  have h3 := re_sq_add_im_sq y.2
  have h4 : bowl y ≤ 1 := by nlinarith [sq_nonneg (y.1 : ℂ).re]
  have h5 : 3 - 2 * (y.1 : ℂ).re - 2 * (y.2 : ℂ).re = bowl y := rfl
  have h6 : 0 ≤ (y.1 : ℂ).re := by
    by_contra! h
    nlinarith [sq_nonneg (y.2 : ℂ).im]
  have h7 : √(1 - bowl y ^ 2) = (y.1 : ℂ).re := by
    rw [h1, show 1 - (y.1 : ℂ).im ^ 2 = (y.1 : ℂ).re ^ 2 by linarith, Real.sqrt_sq h6]
  have h8 : rimHeight (bowl y) = (y.2 : ℂ).re := by
    rw [rimHeight, h7]
    linarith
  obtain ⟨h9, h10, h11⟩ := bowl_rim hσ ⟨hb, h4⟩
  have h12 := rimHeight_mem ⟨hb, h4⟩
  have h13 (σ : ℝ) (h : σ = 1 ∨ σ = -1) (z w : Circle) (hr : (z : ℂ).re = (w : ℂ).re)
      (hz : 0 ≤ σ * (z : ℂ).im) (hw : 0 ≤ σ * (w : ℂ).im) : z = w := by
    refine Circle.ext (Complex.ext hr ?_)
    have h := re_sq_add_im_sq z
    have h' := re_sq_add_im_sq w
    have h2 : (σ * (z : ℂ).im) ^ 2 = (σ * (w : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow]
      rw [hr] at h
      rw [show (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 by linarith]
    have h3 := (sq_eq_sq₀ hz hw).1 h2
    rcases ‹σ = 1 ∨ σ = -1› with rfl | rfl <;> linarith
  refine ⟨h4, Prod.ext ?_ (h13 σ hσ _ _ ?_ h11 hy)⟩
  · refine h13 1 (.inl rfl) _ _ ?_ ?_ ?_
    · change (Circle.exp (Real.arcsin (bowl y)) : ℂ).re = _
      rw [re_circleExp, Real.cos_arcsin, h7]
    · change 0 ≤ 1 * (Circle.exp (Real.arcsin (bowl y)) : ℂ).im
      rw [im_circleExp, Real.sin_arcsin (by linarith) h4]
      linarith
    · linarith
  · change (Circle.exp (σ * Real.arccos (rimHeight (bowl y))) : ℂ).re = _
    rw [re_circleExp, ← h8]
    rcases hσ with rfl | rfl
    · rw [one_mul, Real.cos_arccos h12.1 h12.2]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos h12.1 h12.2]

/-! ### The ovals -/

/-- The point of the circle with the angle `s` for which `sin (s / 2)` is `r`. -/
def halfPoint (r : ℝ) : Circle := Circle.exp (2 * Real.arcsin r)

/-- The number `sin (s / 2)` for the point with the angle `s` between `-π` and `π`. -/
def halfSin (z : Circle) : ℝ := Real.sin ((z : ℂ).arg / 2)

/-- The real part of `halfPoint r`. -/
theorem re_halfPoint {r : ℝ} (h : r ∈ Icc (-1 : ℝ) 1) : (halfPoint r : ℂ).re = 1 - 2 * r ^ 2 := by
  rw [halfPoint, re_circleExp, Real.cos_two_mul', Real.cos_arcsin, Real.sin_arcsin h.1 h.2,
    Real.sq_sqrt (by nlinarith [h.1, h.2])]
  ring

/-- The imaginary part of `halfPoint r`. -/
theorem im_halfPoint {r : ℝ} (h : r ∈ Icc (-1 : ℝ) 1) :
    (halfPoint r : ℂ).im = 2 * r * √(1 - r ^ 2) := by
  rw [halfPoint, im_circleExp, Real.sin_two_mul, Real.cos_arcsin, Real.sin_arcsin h.1 h.2]

/-- The point is determined by `halfSin`. -/
theorem halfPoint_halfSin (z : Circle) : halfPoint (halfSin z) = z := by
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  rw [halfPoint, halfSin, Real.arcsin_sin (by linarith) (by linarith),
    mul_div_cancel₀ _ two_ne_zero]
  exact Circle.exp_arg z

/-- The real part in terms of `halfSin`. -/
theorem re_eq_halfSin (z : Circle) : (z : ℂ).re = 1 - 2 * halfSin z ^ 2 := by
  conv_lhs => rw [← halfPoint_halfSin z]
  exact re_halfPoint ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

/-- The point of the oval at the level `u` in the direction `w`. -/
def oval (q : ℝ × Circle) : Circle × Circle :=
  (halfPoint (√(1 + q.1) / 2 * (q.2 : ℂ).re), halfPoint (√(1 + q.1) / 2 * (q.2 : ℂ).im))

/-- The direction of a point on its oval. -/
def ovalAngle (y : Circle × Circle) : Circle := Complex.circleArg ⟨halfSin y.1, halfSin y.2⟩

/-- The ovals are round in the coordinates `halfSin`. -/
theorem sq_sqrt_div {u : ℝ} (hu : -1 ≤ u) (w : Circle) :
    (√(1 + u) / 2 * (w : ℂ).re) ^ 2 + (√(1 + u) / 2 * (w : ℂ).im) ^ 2 = (1 + u) / 4 := by
  rw [mul_pow, mul_pow, ← mul_add, re_sq_add_im_sq, div_pow, Real.sq_sqrt (by linarith)]
  ring

/-- The coordinates of the ovals up to the level `3` lie between `-1` and `1`. -/
theorem mem_Icc_of_sq {u r s : ℝ} (hu : u ≤ 3) (h : r ^ 2 + s ^ 2 = (1 + u) / 4) :
    r ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith

/-- The oval at the level `u` consists of points with this value. -/
theorem bowl_oval {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 3) (w : Circle) : bowl (oval (u, w)) = u := by
  have h := sq_sqrt_div hu.1 w
  rw [bowl, oval, re_halfPoint (mem_Icc_of_sq hu.2 h),
    re_halfPoint (mem_Icc_of_sq hu.2 ((add_comm _ _).trans h))]
  linarith

/-- The number `halfSin` of the point `halfPoint r` is `r`. -/
theorem halfSin_halfPoint {r : ℝ} (h : r ∈ Ioo (-1 : ℝ) 1) : halfSin (halfPoint r) = r := by
  have h1 := Real.neg_pi_div_two_lt_arcsin.2 h.1
  have h2 := Real.arcsin_lt_pi_div_two.2 h.2
  rw [halfSin, halfPoint, Circle.arg_exp (by linarith) (by linarith),
    mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin h.1.le h.2.le]

/-- The direction of a point of an oval. -/
theorem ovalAngle_oval {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 3) (w : Circle) :
    ovalAngle (oval (u, w)) = w := by
  have h := sq_sqrt_div hu.1.le w
  have h0 : 0 < √(1 + u) / 2 := by
    have := Real.sqrt_pos.2 (show 0 < 1 + u by linarith [hu.1])
    positivity
  have h1 {r s : ℝ} (h : r ^ 2 + s ^ 2 = (1 + u) / 4) : r ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [hu.2]
  rw [ovalAngle, oval, halfSin_halfPoint (h1 h), halfSin_halfPoint (h1 ((add_comm _ _).trans h))]
  convert Complex.circleArg_ofReal_mul_coe h0 w using 2
  apply Complex.ext <;> simp

/-- Every point lies on its oval in its direction. -/
theorem oval_ovalAngle (y : Circle × Circle) : oval (bowl y, ovalAngle y) = y := by
  set c : ℂ := ⟨halfSin y.1, halfSin y.2⟩ with hc
  have h1 : √(1 + bowl y) / 2 = ‖c‖ := by
    rw [bowl, re_eq_halfSin, re_eq_halfSin, Complex.norm_eq_sqrt_sq_add_sq, show
      1 + (3 - 2 * (1 - 2 * halfSin y.1 ^ 2) - 2 * (1 - 2 * halfSin y.2 ^ 2)) =
        2 ^ 2 * (c.re ^ 2 + c.im ^ 2) by rw [hc]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), mul_div_cancel_left₀ _ two_ne_zero]
  have h2 : (‖c‖ : ℂ) * ovalAngle y = c := Complex.norm_mul_circleArg c
  have h3 : ‖c‖ * (ovalAngle y : ℂ).re = halfSin y.1 := by simpa [hc] using congrArg Complex.re h2
  have h4 : ‖c‖ * (ovalAngle y : ℂ).im = halfSin y.2 := by simpa [hc] using congrArg Complex.im h2
  rw [oval, h1, h3, h4, halfPoint_halfSin, halfPoint_halfSin]

/-- The point of the oval depends continuously on level and direction. -/
theorem continuous_oval : Continuous oval := by
  have h (f : ℂ → ℝ) (hf : Continuous f) : Continuous fun q : ℝ × Circle =>
      halfPoint (√(1 + q.1) / 2 * f q.2) :=
    Circle.exp.continuous.comp (continuous_const.mul (Real.continuous_arcsin.comp
      (((Real.continuous_sqrt.comp (continuous_const.add continuous_fst)).div_const 2).mul
        (hf.comp (continuous_subtype_val.comp continuous_snd)))))
  exact (h _ Complex.continuous_re).prodMk (h _ Complex.continuous_im)

/-- The ovals are smooth curves. -/
theorem contMDiff_oval {u : ℝ} (hu : u ∈ Ico (-1 : ℝ) 3) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun φ => oval (u, Circle.exp φ) := by
  have h (φ : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ fun φ : ℝ => f (Circle.exp φ))
      (h1 : (√(1 + u) / 2 * f (Circle.exp φ)) ^ 2 < 1) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞
        (fun φ => halfPoint (√(1 + u) / 2 * f (Circle.exp φ))) φ := by
    refine contMDiff_circleExp.contMDiffAt.comp φ (contDiffAt_const.mul (ContDiffAt.comp φ
      (Real.contDiffAt_arcsin (fun h => ?_) fun h => ?_)
      (contDiffAt_const.mul hf.contDiffAt))).contMDiffAt <;> rw [h] at h1 <;> norm_num at h1
  intro φ
  have h1 := sq_sqrt_div hu.1 (Circle.exp φ)
  refine (h φ (f := Complex.re) ?_ ?_).prodMk (h φ (f := Complex.im) ?_ ?_)
  · simpa only [re_circleExp] using Real.contDiff_cos
  · nlinarith [hu.2]
  · simpa only [im_circleExp] using Real.contDiff_sin
  · nlinarith [hu.2]

/-- The function `halfSin` is continuous off `-1`. -/
theorem continuousAt_halfSin {z : Circle} (hz : (z : ℂ) ∈ Complex.slitPlane) :
    ContinuousAt halfSin z :=
  Real.continuous_sin.continuousAt.comp
    (((Complex.continuousAt_arg hz).comp continuous_subtype_val.continuousAt).div_const 2)

/-- Off the ends of the ovals neither coordinate is `-1`. -/
theorem mem_slitPlane {z w : Circle} (h : 0 < (z : ℂ).re + (w : ℂ).re) :
    (z : ℂ) ∈ Complex.slitPlane := by
  refine or_iff_not_imp_right.2 fun h2 => ?_
  have h3 := re_sq_add_im_sq z
  rw [not_not.1 h2] at h3
  nlinarith [re_sq_add_im_sq w, sq_nonneg (w : ℂ).im]

/-- The direction is continuous away from the origin and below the level `3`. -/
theorem continuousOn_ovalAngle : ContinuousOn ovalAngle {y | bowl y ∈ Ioo (-1 : ℝ) 3} := by
  intro y hy
  have h1 : 0 < (y.1 : ℂ).re + (y.2 : ℂ).re := by
    have := hy.2
    rw [bowl] at this
    linarith
  have h2 : ContinuousAt (fun y : Circle × Circle => (⟨halfSin y.1, halfSin y.2⟩ : ℂ)) y := by
    refine Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (ContinuousAt.prodMk
      (ContinuousAt.comp (continuousAt_halfSin (mem_slitPlane h1)) continuousAt_fst)
      (ContinuousAt.comp (continuousAt_halfSin (mem_slitPlane (w := y.1) ?_)) continuousAt_snd))
    rwa [add_comm]
  refine ((Complex.continuousAt_circleArg fun h3 => ?_).comp h2).continuousWithinAt
  have h4 := hy.1
  have h5 : halfSin y.1 = 0 := congrArg Complex.re h3
  have h6 : halfSin y.2 = 0 := congrArg Complex.im h3
  rw [bowl, re_eq_halfSin, re_eq_halfSin, h5, h6] at h4
  norm_num at h4

/-! ### The part of an oval inside of the piece -/

/-- The function `sin s` on a small oval increases with the real part of the direction. -/
theorem im_oval_le {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) {w w' : Circle}
    (h : (w : ℂ).re ≤ (w' : ℂ).re) :
    ((oval (u, w)).1 : ℂ).im ≤ ((oval (u, w')).1 : ℂ).im := by
  have h1 (w : Circle) : |√(1 + u) / 2 * (w : ℂ).re| ≤ √2 / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt zero_le_two]
    linarith [sq_sqrt_div hu.1 w, sq_nonneg (√(1 + u) / 2 * (w : ℂ).im), hu.2]
  have h3 (w : Circle) : ((oval (u, w)).1 : ℂ).im =
      Real.sin (2 * Real.arcsin (√(1 + u) / 2 * (w : ℂ).re)) := im_circleExp _
  rw [h3, h3]
  refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (mul_le_mul_of_nonneg_left
    (Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_left h (by positivity))) zero_le_two)
  · have h2 : -(Real.pi / 4) ≤ Real.arcsin (√(1 + u) / 2 * (w : ℂ).re) := by
      refine (Real.le_arcsin_iff_sin_le' ⟨?_, ?_⟩).2 ?_
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · rw [Real.sin_neg, Real.sin_pi_div_four]
        exact (abs_le.1 (h1 w)).1
    linarith
  · have h2 : Real.arcsin (√(1 + u) / 2 * (w' : ℂ).re) ≤ Real.pi / 4 := by
      refine (Real.arcsin_le_iff_le_sin' ⟨?_, ?_⟩).2 ?_
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · rw [Real.sin_pi_div_four]
        exact (abs_le.1 (h1 w')).2
    linarith

/-- The function `cut` on an oval. -/
theorem cut_oval {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 3) (w : Circle) :
    cut (oval (u, w)) = u - ((oval (u, w)).1 : ℂ).im := by
  rw [cut, bowl_oval hu]

/-- The function `cut` is not positive in the direction `1`. -/
theorem cut_oval_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : cut (oval (u, 1)) ≤ 0 := by
  have h1 : 0 ≤ 1 + u := by linarith [hu.1]
  have h2 := Real.sq_sqrt h1
  have h3 : √(1 + u) / 2 * ((1 : Circle) : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
    rw [Circle.coe_one, Complex.one_re, mul_one]
    constructor <;> nlinarith [Real.sqrt_nonneg (1 + u), hu.2]
  rw [cut_oval ⟨by linarith, by linarith [hu.2]⟩, sub_nonpos, oval, im_halfPoint h3,
    Circle.coe_one, Complex.one_re, mul_one, div_pow, h2]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by linarith [hu.2]), mul_pow, div_pow, h2]
  nlinarith [hu.1, hu.2]

/-- Maps of a circle to the part of a small oval inside of the piece extend to the plane. -/
theorem exists_extension_arc {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {f : ℂ → Circle × Circle}
    (hf : ContinuousOn f (sphere 0 1))
    (h : ∀ z ∈ sphere (0 : ℂ) 1, bowl (f z) = u ∧ 0 < cut (f z)) :
    ∃ k : C(ℂ, Circle × Circle), (∀ z, bowl (k z) = u ∧ 0 < cut (k z)) ∧
      EqOn k f (sphere 0 1) := by
  have hu' : u ∈ Icc (-1 : ℝ) 3 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let T : Set ℝ := {θ | θ ∈ Icc (-Real.pi) Real.pi ∧ 0 < cut (oval (u, Circle.exp (Real.pi + θ)))}
  have hT : OrdConnected T := ⟨fun x hx y hy z hz => by
    have h1 : z ∈ Icc (-Real.pi) Real.pi := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
    obtain ⟨v, hv, h2⟩ : ∃ v ∈ T, |z| ≤ |v| := by
      rcases le_total 0 z with h | h
      · exact ⟨y, hy, abs_le_abs_of_nonneg h hz.2⟩
      · exact ⟨x, hx, abs_le_abs_of_nonpos h hz.1⟩
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) (abs_le.2 hv.1) h2
    have h4 := hv.2
    rw [Real.cos_abs, Real.cos_abs] at h3
    refine ⟨h1, ?_⟩
    rw [cut_oval hu'] at h4 ⊢
    refine h4.trans_le (sub_le_sub_left (im_oval_le ⟨hu'.1, hu.2.le⟩ ?_) _)
    rw [re_circleExp, re_circleExp, add_comm, Real.cos_add_pi, add_comm, Real.cos_add_pi]
    exact neg_le_neg h3⟩
  have hw {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
      Circle.exp (Real.pi + (-(ovalAngle (f z) : ℂ)).arg) = ovalAngle (f z) := by
    refine Circle.ext ?_
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
    have h1 := Circle.exp_arg (-ovalAngle (f z))
    have h2 := congrArg (Subtype.val : Circle → ℂ) h1
    rw [Circle.coe_neg] at h2
    rw [h2, neg_neg]
  have hf' {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
      oval (u, Circle.exp (Real.pi + (-(ovalAngle (f z) : ℂ)).arg)) = f z := by
    rw [hw hz, ← (h z hz).1, oval_ovalAngle]
  have hne {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : -(ovalAngle (f z) : ℂ) ∈ Complex.slitPlane := by
    by_contra h1
    rw [Complex.mem_slitPlane_iff, not_or, not_not, not_lt, Complex.neg_re, Complex.neg_im,
      neg_nonpos, neg_eq_zero] at h1
    have h2 := re_sq_add_im_sq (ovalAngle (f z))
    have h3 : ovalAngle (f z) = 1 := Circle.ext (Complex.ext (by
      rw [Circle.coe_one, Complex.one_re]
      nlinarith [h1.1]) h1.2)
    have h4 := (h z hz).2
    rw [← hf' hz, hw hz, h3] at h4
    exact h4.not_ge (cut_oval_one ⟨hu.1, hu.2.le⟩)
  have hc : Continuous fun z : sphere (0 : ℂ) 1 => -(ovalAngle (f z) : ℂ) := by
    refine (continuous_subtype_val.comp
      ((continuousOn_ovalAngle.comp hf fun z hz => ?_).comp_continuous continuous_subtype_val
        Subtype.prop)).neg
    change bowl (f z) ∈ Ioo (-1) 3
    rw [(h z hz).1]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let q : C(sphere (0 : ℂ) 1, ℝ) := ⟨fun z => (-(ovalAngle (f z) : ℂ)).arg,
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (hne z.2)) hc.continuousAt⟩
  have hq (z) : q z ∈ T := ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, by
    change 0 < cut (oval (u, Circle.exp (Real.pi + (-(ovalAngle (f z) : ℂ)).arg)))
    rw [hf' z.2]
    exact (h z z.2).2⟩
  obtain ⟨g, hg, hgq⟩ := q.exists_restrict_eq_forall_mem_of_closed hq ⟨_, hq ⟨1, by simp⟩⟩
    isClosed_sphere
  refine ⟨⟨fun z => oval (u, Circle.exp (Real.pi + g z)), continuous_oval.comp
    (continuous_const.prodMk (Circle.exp.continuous.comp (continuous_const.add g.continuous)))⟩,
    fun z => ⟨bowl_oval hu' _, (hg z).2⟩, fun z hz => ?_⟩
  have h1 : g z = q ⟨z, hz⟩ := DFunLike.congr_fun hgq ⟨z, hz⟩
  change oval (u, Circle.exp (Real.pi + g z)) = f z
  rw [h1]
  exact hf' hz

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

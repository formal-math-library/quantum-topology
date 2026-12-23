/-
Loops around the circle of the twist of a crossing, and their images under the twist.
-/
import Canon.Lemmas.Knot.CrossingTwist.Core
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.SeifertMatrixTransport

/-!
# Loops around the circle of the twist

In a coordinate ball, a small meridian of the circle left out by the twist links it once.  The
twist fixes a longer loop that is homotopic to it, through the axis of the twist, and turns the
small meridian once around the circle.

## Main definitions

* `Knot.CrossingTwist.meridianLoop`: the small meridian in the ball.
* `Knot.CrossingTwist.axisLoop`: a loop through the axis and outside the support.

## Main results

* `Knot.CrossingTwist.linkingWith_meridianLoop`, `Knot.CrossingTwist.linkingWith_axisLoop`: both
  link the circle once.
-/

open Set Function
open scoped ContDiff Topology Manifold unitInterval

noncomputable section

namespace Knot.CrossingTwist

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

/-- The coordinates around the circle stay in the standard ball near it. -/
theorem tubeMap_mem_standardBall {x : ℝ × ℂ} (h1 : |x.2.re| ≤ 3 / 2) (h2 : |x.2.im| ≤ 3 / 2) :
    tubeMap x ∈ Skein.standardBall := by
  have hn := normSq_tubeMap x
  simp [planeCoord, Complex.normSq_apply] at hn
  have ha := axisCoord_tubeMap x
  simp [axisCoord] at ha
  rw [abs_le] at h1 h2
  have hP : -(21 / 8) ≤ tubeMap x 0 + tubeMap x 1 ∧ tubeMap x 0 + tubeMap x 1 ≤ 21 / 8 := by
    constructor <;> nlinarith [mul_self_nonneg (tubeMap x 2)]
  have hz : -(21 / 8) ≤ tubeMap x 2 ∧ tubeMap x 2 ≤ 21 / 8 := by
    constructor <;> nlinarith [mul_self_nonneg (tubeMap x 0 + tubeMap x 1)]
  intro k
  rw [abs_le]
  fin_cases k <;> constructor <;> simp <;> linarith

/-- The real and imaginary parts are bounded by the modulus. -/
theorem re_im_le_of_norm_le {w : ℂ} {a : ℝ} (h : ‖w‖ ≤ a) : |w.re| ≤ a ∧ |w.im| ≤ a :=
  ⟨(Complex.abs_re_le_norm w).trans h, (Complex.abs_im_le_norm w).trans h⟩

include hinj in
/-- Near the circle the image of a point lies on its image only if the point lies on it. -/
theorem apply_tubeMap_mem_image_iff {x : ℝ × ℂ} (hx : ‖x.2‖ ≤ 3 / 2) :
    φ (tubeMap x) ∈ φ '' coreSet ↔ x.2 = 0 := by
  rw [← tubeMap_mem_coreSet_iff (x := x) (by linarith)]
  obtain ⟨h1, h2⟩ := re_im_le_of_norm_le hx
  exact ⟨fun ⟨q, hq, he⟩ => hinj (supportSet_subset_standardBall (coreSet_subset_supportSet hq))
    (tubeMap_mem_standardBall h1 h2) he ▸ hq, fun h => mem_image_of_mem φ h⟩

/-- The small meridian, as a curve. -/
def meridianCurve (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  φ (tubeMap (0, δ * Complex.exp (t * Complex.I)))

include hφ in
/-- The meridian curve is smooth. -/
theorem contDiff_meridianCurve (δ : ℝ) : ContDiff ℝ ∞ (meridianCurve φ δ) :=
  hφ.comp (contDiff_tubeMap.comp (contDiff_const.prodMk (contDiff_const.mul
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))))

/-- The meridian curve has period `2π`. -/
theorem periodic_meridianCurve (δ : ℝ) :
    Function.Periodic (meridianCurve φ δ) (2 * Real.pi) := fun t => by
  simp only [meridianCurve]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The small meridian of the circle in the ball, as a loop. -/
def meridianLoop (δ : ℝ) : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
  curveLoop (meridianCurve φ δ) (contDiff_meridianCurve hφ δ).continuous (periodic_meridianCurve δ)

include hinj in
/-- The small meridian misses the circle. -/
theorem meridianLoop_notMem {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : Circle) :
    meridianLoop hφ δ z ∉ φ '' coreSet := by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  rw [meridianLoop, curveLoop_exp, meridianCurve, apply_tubeMap_mem_image_iff hinj]
  · simp [hδ.ne', Complex.exp_ne_zero]
  · simp [abs_of_pos hδ]
    linarith

/-- A diffeomorphism of the plane of the disc coordinate onto a disc. -/
def squash (r : ℝ) (w : ℂ) : ℂ := ((r / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w

/-- The squashing map is smooth. -/
theorem contDiff_squash (r : ℝ) : ContDiff ℝ ∞ (squash r) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.div
    ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt fun w => by positivity)
    fun w => by positivity)).mul contDiff_id

/-- The squashing map lands in the open disc of radius `r`. -/
theorem norm_squash_lt {r : ℝ} (hr : 0 < r) (w : ℂ) : ‖squash r w‖ < r := by
  have h : ‖w‖ < Real.sqrt (1 + ‖w‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  rw [squash, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left h hr

/-- The squashing map is injective. -/
theorem squash_injective {r : ℝ} (hr : 0 < r) : Injective (squash r) := by
  intro w w' h
  have key : ∀ u : ℂ, ‖u‖ ^ 2 * (r ^ 2 - ‖squash r u‖ ^ 2) = ‖squash r u‖ ^ 2 := fun u => by
    have hs : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [squash, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_pow, div_pow, hs]
    field_simp
    ring
  have hlt : ‖squash r w‖ ^ 2 < r ^ 2 := by
    nlinarith [norm_squash_lt hr w, norm_nonneg (squash r w)]
  have hn : ‖w‖ ^ 2 = ‖w'‖ ^ 2 := by
    have h1 := key w
    have h2 := key w'
    rw [← h] at h2
    exact mul_right_cancel₀ (sub_pos.2 hlt).ne' (h1.trans h2.symm)
  rw [squash, squash, hn] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h

/-- The velocity of a curve given by axis coordinates has the velocities as coordinates. -/
theorem hasDerivAt_axisPoint {a : ℝ → ℝ} {b : ℝ → ℂ} {a' : ℝ} {b' : ℂ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => axisPoint (a t) (b t)) (axisPoint a' b') t := by
  let A : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => axisPoint x.1 x.2
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [axisPoint] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [axisPoint] <;> ring }
  exact A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hb)

include hφ hinj hdet in
/-- The small meridian links the circle once. -/
theorem linkingIntegral_meridianCurve {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    linkingIntegral (coreKnot hφ hinj hdet 0) (meridianCurve φ δ) = 4 * Real.pi := by
  set r : ℝ := Real.sqrt 2 * δ with hr
  have hr0 : 0 < r := by positivity
  have hr3 : r ≤ 3 / 2 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  let G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x => tubeMap (x.1, squash r x.2)
  let F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x => φ (G x)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_tubeMap.comp (contDiff_fst.prodMk ((contDiff_squash r).comp contDiff_snd))
  have hF : ContDiff ℝ ∞ F := hφ.comp hG
  have hline : ∀ v, fderiv ℝ F (0, 0) v =
      fderiv ℝ φ (G (0, 0)) (deriv (fun t : ℝ => G (t • v)) 0) := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => G (t • v)) (fderiv ℝ G (0, 0) v) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h3 : HasFDerivAt G (fderiv ℝ G (0, 0)) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact ((hG.differentiable (by simp)) (0, 0)).hasFDerivAt
      exact h3.comp_hasDerivAt 0 h2
    rw [h1.deriv, fderiv_fun_comp (0, 0) ((hφ.differentiable (by simp)) _)
      ((hG.differentiable (by simp)) _), ContinuousLinearMap.comp_apply]
  have hσ : HasDerivAt (fun t : ℝ => r / Real.sqrt (1 + t ^ 2) * t) r 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r / Real.sqrt (1 + t ^ 2)) 0 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by norm_num)
      have h2 := (hasDerivAt_const (0 : ℝ) r).fun_div this (by norm_num)
      refine h2.congr_deriv ?_
      simp
    simpa using h1.fun_mul (hasDerivAt_id (0 : ℝ))
  have hd0 : deriv (fun t : ℝ => G (t • ((1, 0) : ℝ × ℂ))) 0 =
      axisPoint 0 (9 / 4 * Complex.I) := by
    have hb : HasDerivAt (fun t : ℝ => ((9 / 4 : ℝ) : ℂ) * Complex.exp (t * Complex.I))
        (9 / 4 * Complex.I) 0 := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      simpa using h1.const_mul ((9 / 4 : ℝ) : ℂ)
    refine HasDerivAt.deriv ?_
    refine (hasDerivAt_axisPoint (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hb).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [G, tubeMap, squash]
  have hd1 : deriv (fun t : ℝ => G (t • ((0, 1) : ℝ × ℂ))) 0 = axisPoint r 0 := by
    refine HasDerivAt.deriv ?_
    refine (hasDerivAt_axisPoint hσ
      (hasDerivAt_const (0 : ℝ) ((9 / 4 : ℝ) : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [G, tubeMap, squash]
  have hd2 : deriv (fun t : ℝ => G (t • ((0, Complex.I) : ℝ × ℂ))) 0 =
      axisPoint 0 ((r / 4 : ℝ) : ℂ) := by
    refine HasDerivAt.deriv ?_
    refine (hasDerivAt_axisPoint (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (((hσ.div_const 4).const_add (9 / 4)).ofReal_comp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [G, tubeMap, squash]
  have hdet3 : ∀ (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x y z,
      GaussLinking.det3 (coords3 (D x)) (coords3 (D y)) (coords3 (D z)) =
        D.det * GaussLinking.det3 (coords3 x) (coords3 y) (coords3 z) := by
    intro D x y z
    have e : ∀ a b c : EuclideanSpace ℝ (Fin 3), GaussLinking.det3 (coords3 a) (coords3 b)
        (coords3 c) =
        (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
      intro a b c
      simp [Matrix.det_fin_three, GaussLinking.det3, coords3_apply]
      ring
    rw [e, e, det_rows_map]
  have hD : 0 < GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) := by
    rw [hline, hline, hline, hd0, hd1, hd2, hdet3]
    refine mul_pos (hdet _) ?_
    simp [GaussLinking.det3, coords3_apply, axisPoint]
    nlinarith
  have h := linkingIntegral_core_meridian (F := F) (hF.of_le ENat.LEInfty.out)
    (fun t w => by simp only [F, G, tubeMap_periodic])
    (fun s t w w' h => by
      obtain ⟨a1, a2⟩ := re_im_le_of_norm_le ((norm_squash_lt hr0 w).le.trans hr3)
      obtain ⟨b1, b2⟩ := re_im_le_of_norm_le ((norm_squash_lt hr0 w').le.trans hr3)
      obtain ⟨e1, e2⟩ := tubeMap_injective (w := squash r w) (w' := squash r w')
        (by linarith [norm_squash_lt hr0 w])
        (by linarith [norm_squash_lt hr0 w'])
        (hinj (tubeMap_mem_standardBall a1 a2) (tubeMap_mem_standardBall b1 b2) h)
      exact ⟨squash_injective hr0 e1, e2⟩) hD.ne'
  rw [Real.sign_of_pos hD, mul_one] at h
  have e1 : (fun s => F (s, 0)) = coreKnot hφ hinj hdet 0 := by
    funext s
    simp [F, G, squash, coreKnot_apply]
  have e2 : (fun θ : ℝ => F (0, Complex.exp (θ * Complex.I))) = meridianCurve φ δ := by
    funext θ
    simp only [F, G, meridianCurve, squash, Complex.norm_exp_ofReal_mul_I, hr]
    rw [show Real.sqrt 2 * δ / Real.sqrt (1 + 1 ^ 2) = δ by
      norm_num]
  rwa [e1, e2] at h

/-- The linking number of the circle with the small meridian. -/
theorem linkingWith_meridianLoop {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ z, meridianLoop hφ δ z ∉ range (coreKnot hφ hinj hdet 0)) :
    linkingWith (((coreKnot hφ hinj hdet).contDiff 0).of_le ENat.LEInfty.out)
      ((coreKnot hφ hinj hdet).periodic 0) (meridianLoop hφ δ) h = 1 := by
  have h1 := linkingWith_mul_eq (((coreKnot hφ hinj hdet).contDiff 0).of_le ENat.LEInfty.out)
    ((coreKnot hφ hinj hdet).periodic 0)
    ((contDiff_meridianCurve hφ δ).of_le ENat.LEInfty.out) (meridianLoop hφ δ) h
    fun t => curveLoop_exp _ _ _ t
  rw [linkingIntegral_meridianCurve hφ hinj hdet hδ hδ1] at h1
  exact_mod_cast mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0)
    (h1.trans (one_mul _).symm)

/-! ### A loop that the twist fixes -/

/-- The clipped height of the fixed loop. -/
def axisHeight (t : ℝ) : ℝ := min (8 / 3) (max 0 (9 / 4 + 5 * Real.sin t))

/-- The points of the fixed loop in standard coordinates. -/
def axisCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (6 / 5 * Real.cos t) (axisHeight t : ℂ)

/-- The height of the axis curve lies in `[0, 8/3]`. -/
theorem axisHeight_mem (t : ℝ) : axisHeight t ∈ Icc (0 : ℝ) (8 / 3) :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Small real axis coordinates give points of the standard ball. -/
theorem axisPoint_real_mem_standardBall {s P : ℝ} (hs : |s| ≤ 3 / 2)
    (hP : P ∈ Icc (0 : ℝ) (8 / 3)) :
    axisPoint s (P : ℂ) ∈ Skein.standardBall := by
  rw [abs_le] at hs
  intro k
  rw [abs_le]
  fin_cases k <;> constructor <;> simp [axisPoint] <;> linarith [hP.1, hP.2]

/-- The fixed loop is fixed by the twist. -/
theorem twistMap_axisCurve (t : ℝ) :
    axisCurve t ∉ coreSet ∧ twistMap (axisCurve t) = axisCurve t := by
  by_cases hs : axisCurve t ∈ supportSet
  · have h1 := hs.1
    have h2 := hs.2
    simp [axisCurve, Complex.normSq_apply] at h1 h2
    have hP := axisHeight_mem t
    have hP2 : axisHeight t ≤ 5 / 2 := by nlinarith [hP.1]
    have hsin : 11 / 20 ≤ |Real.sin t| := by
      have := Real.sin_sq_add_cos_sq t
      rw [← sq_abs (Real.sin t)] at this
      nlinarith [abs_nonneg (Real.sin t)]
    have h0 : axisHeight t = 0 := by
      rcases le_abs.1 hsin with h | h
      · exfalso
        have : axisHeight t = 8 / 3 :=
          min_eq_left (le_max_of_le_right (by linarith))
        linarith
      · rw [axisHeight, max_eq_left (by linarith), min_eq_right (by norm_num)]
    refine ⟨fun hc => ?_, twistMap_of_planeCoord_eq_zero (by simp [axisCurve, h0])⟩
    have := hc.2
    simp [axisCurve, h0] at this
    norm_num at this
  · exact ⟨fun hc => hs (coreSet_subset_supportSet hc), twistMap_eq_self hs⟩

/-- The axis curve is continuous. -/
theorem continuous_axisCurve : Continuous axisCurve := by
  have h : Continuous fun x : ℝ × ℂ => axisPoint x.1 x.2 := contDiff_axisPoint.continuous
  exact h.comp ((continuous_const.mul Real.continuous_cos).prodMk
    (Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.max (by fun_prop)))))

/-- The fixed loop has period `2π`. -/
theorem periodic_axisCurve (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun t => φ (axisCurve t)) (2 * Real.pi) := fun t => by
  simp [axisCurve, axisHeight]

/-- The fixed loop in the ball. -/
def axisLoop : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
  curveLoop (fun t => φ (axisCurve t)) (hφ.continuous.comp continuous_axisCurve)
    (periodic_axisCurve φ)

include hinj in
/-- The fixed loop misses the circle. -/
theorem axisLoop_notMem (z : Circle) : axisLoop hφ z ∉ φ '' coreSet := by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  rw [axisLoop, curveLoop_exp]
  rintro ⟨q, hq, he⟩
  refine (twistMap_axisCurve t).1
    (hinj (supportSet_subset_standardBall (coreSet_subset_supportSet hq)) ?_ he ▸ hq)
  refine axisPoint_real_mem_standardBall ?_ (axisHeight_mem t)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]

include hinj in
/-- The twist in the ball fixes the loop. -/
theorem ballTwist_axisLoop (z : Circle) : ballTwist φ (axisLoop hφ z) = axisLoop hφ z := by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  rw [axisLoop, curveLoop_exp, ballTwist_apply hinj, (twistMap_axisCurve t).2]
  refine axisPoint_real_mem_standardBall ?_ (axisHeight_mem t)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]

/-- The linking number of the circle with the fixed loop. -/
theorem linkingWith_axisLoop
    (h : ∀ z, axisLoop hφ z ∉ range (coreKnot hφ hinj hdet 0)) :
    linkingWith (((coreKnot hφ hinj hdet).contDiff 0).of_le ENat.LEInfty.out)
      ((coreKnot hφ hinj hdet).periodic 0) (axisLoop hφ) h = 1 := by
  have hμ : ∀ z, meridianLoop hφ 1 z ∉ range (coreKnot hφ hinj hdet 0) := fun z => by
    rw [range_coreKnot]
    exact meridianLoop_notMem hφ hinj one_pos le_rfl z
  refine Eq.trans ?_ (linkingWith_meridianLoop hφ hinj hdet one_pos le_rfl hμ)
  let P : C(I × Circle, ℝ × ℂ) :=
    ⟨fun x => ((1 - (x.1 : ℝ)) * (6 / 5 * (x.2 : ℂ).re) + (x.1 : ℝ) * (x.2 : ℂ).re,
      (((1 - (x.1 : ℝ)) * min (8 / 3) (max 0 (9 / 4 + 5 * (x.2 : ℂ).im)) +
        (x.1 : ℝ) * (9 / 4 + (x.2 : ℂ).im / 4) : ℝ) : ℂ)), by fun_prop⟩
  refine linkingWith_eq_of_homotopy _ _ _ _
    ⟨fun x => φ (axisPoint (P x).1 (P x).2),
      hφ.continuous.comp (contDiff_axisPoint.continuous.comp P.continuous)⟩ (fun x => ?_)
    (fun z => ?_) fun z => ?_
  · obtain ⟨u, z⟩ := x
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [range_coreKnot]
    simp only [ContinuousMap.coe_mk, P, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hu0 := u.2.1
    have hu1 := u.2.2
    set Q := min (8 / 3 : ℝ) (max 0 (9 / 4 + 5 * Real.sin t)) with hQdef
    have hQ : Q ∈ Icc (0 : ℝ) (8 / 3) := axisHeight_mem t
    have hc1 := Real.abs_cos_le_one t
    have hs1 := abs_le.1 (Real.abs_sin_le_one t)
    have hP : (1 - (u : ℝ)) * Q + u * (9 / 4 + Real.sin t / 4) ∈ Icc (0 : ℝ) (8 / 3) := by
      constructor <;> nlinarith [hQ.1, hQ.2]
    rintro ⟨q, hq, he⟩
    have hball : axisPoint ((1 - (u : ℝ)) * (6 / 5 * Real.cos t) + u * Real.cos t)
        (((1 - (u : ℝ)) * Q + u * (9 / 4 + Real.sin t / 4) : ℝ) : ℂ) ∈ Skein.standardBall := by
      refine axisPoint_real_mem_standardBall ?_ hP
      rw [show (1 - (u : ℝ)) * (6 / 5 * Real.cos t) + u * Real.cos t =
        ((1 - u) * (6 / 5) + u) * Real.cos t by ring, abs_mul,
        abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (1 - u) * (6 / 5) + u)]
      nlinarith [abs_nonneg (Real.cos t)]
    have hq' := hinj (supportSet_subset_standardBall (coreSet_subset_supportSet hq)) hball he
    rw [hq'] at hq
    have e1 := hq.1
    have e2 := hq.2
    simp only [axisCoord_axisPoint, planeCoord_axisPoint, Complex.normSq_ofReal] at e1 e2
    have hcos : Real.cos t = 0 := by
      have : ((1 - (u : ℝ)) * (6 / 5) + u) * Real.cos t = 0 := by linarith [e1]
      rcases mul_eq_zero.1 this with h | h
      · nlinarith
      · exact h
    have hPv : (1 - (u : ℝ)) * Q + u * (9 / 4 + Real.sin t / 4) = 9 / 4 := by
      nlinarith [hP.1]
    have hsin : Real.sin t = 1 ∨ Real.sin t = -1 := by
      have := Real.sin_sq_add_cos_sq t
      rw [hcos] at this
      exact sq_eq_one_iff.1 (by linarith)
    rcases hsin with hs | hs <;> rw [hs] at hPv hQdef <;>
      norm_num at hQdef <;> rw [hQdef] at hPv <;> nlinarith
  · obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [axisLoop, curveLoop_exp]
    simp [P, axisCurve, axisHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [meridianLoop, curveLoop_exp]
    simp [P, meridianCurve, tubeMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

end Knot.CrossingTwist

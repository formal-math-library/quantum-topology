/-
The strands of a slide, in plane coordinates in which they cross a rectangle along straight lines.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.FurtherNotions.KirbySlide.CurvedLoop

/-!
# The strands of a slide

A diffeomorphism of the plane straightens the tube of a slide in a rectangle.  In this **box** the
strand that slides and the circle over which it slides are parallel lines before the slide; after
it the strand turns back twice, and the parts between run once round the tube.

## Main definitions and results

* `FurtherNotions.KirbySlide.slideTube`: coordinates near the circle over which the strand slides.
* `FurtherNotions.KirbySlide.slideTube_of_abs_le`: in the box they are linear.
* `FurtherNotions.KirbySlide.slideStrand`: the strand before the slide.
* `FurtherNotions.KirbySlide.slideLoop`: the strand after the slide; its two parts are described by
  `FurtherNotions.KirbySlide.slideLoop_arc` and `FurtherNotions.KirbySlide.slideLoop_strand`.
-/

open Set Function TopologicalSpace Skein.CircleBand RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The coordinates of the tube are positively oriented. -/
theorem fderiv_curvedTube_pos (p : ℝ × ℝ) :
    0 < Manifold.complexCross (fderiv ℝ curvedTube p (1, 0)) (fderiv ℝ curvedTube p (0, 1)) := by
  obtain ⟨v, w, hv, hw, h⟩ := hasDerivAt_curvedTube p.1 p.2
  have hd := (contDiff_curvedTube.differentiable (by simp) p).hasFDerivAt
  have h1 := hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 := hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  rw [h1.unique hv, h2.unique hw, Manifold.complexCross]
  simpa using h

/-- The coordinates of the tube, with the rectangle scaled to fit into the unit disc. -/
def boxMap (z : ℂ) : ℂ :=
  curvedTube (5 / 11 * z.im, 1 / 2 - 2 * z.re)

/-- The scaled coordinates of the tube are smooth. -/
theorem contDiff_boxMap : ContDiff ℝ ∞ boxMap :=
  contDiff_curvedTube.comp ((contDiff_const.mul Complex.imCLM.contDiff).prodMk
    (contDiff_const.sub (contDiff_const.mul Complex.reCLM.contDiff)))

/-- The scaled coordinates of the tube preserve the orientation. -/
theorem det_fderiv_boxMap_pos (z : ℂ) : 0 < (fderiv ℝ boxMap z).det := by
  set p : ℝ × ℝ := (5 / 11 * z.im, 1 / 2 - 2 * z.re)
  let A : ℂ →L[ℝ] ℝ × ℝ := ((5 / 11 : ℝ) • Complex.imCLM).prod ((-2 : ℝ) • Complex.reCLM)
  have hA : HasFDerivAt (fun z : ℂ => (5 / 11 * z.im, 1 / 2 - 2 * z.re)) A z := by
    exact HasFDerivAt.prodMk (Complex.imCLM.hasFDerivAt.const_mul (5 / 11))
      (((Complex.reCLM.hasFDerivAt.const_mul 2).const_sub (1 / 2)).congr_fderiv (neg_smul _ _).symm)
  have h1 := ((contDiff_curvedTube.differentiable (by simp) p).hasFDerivAt.comp z hA).fderiv
  have h2 : ∀ a b : ℝ, fderiv ℝ curvedTube p (a, b) =
      a • fderiv ℝ curvedTube p (1, 0) + b • fderiv ℝ curvedTube p (0, 1) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h3 := fderiv_curvedTube_pos p
  have h4 : A 1 = (0, -2) := by ext <;> simp [A]
  have h5 : A Complex.I = (5 / 11, 0) := by ext <;> simp [A]
  rw [Manifold.det_eq_complexCross, show fderiv ℝ boxMap z = _ from h1,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h4, h5, h2 0 (-2),
    h2 (5 / 11) 0]
  simp only [Manifold.complexCross] at h3 ⊢
  simp
  linarith

/-- Plane coordinates in which the strands of a slide cross a rectangle along straight lines. -/
theorem exists_boxChart : ∃ Θ Ξ : ℂ → ℂ, ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Ξ ∧ (∀ z, Ξ (Θ z) = z) ∧
    (∀ z, Θ (Ξ z) = z) ∧ (∀ z, 0 < (fderiv ℝ Ξ z).det) ∧ ∀ z, ‖z‖ ≤ 1 → Θ z = boxMap z := by
  have hW : IsOpen {z : ℂ | |z.im| < 11 / 10} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  obtain ⟨Θ, hΘ, hev⟩ := Manifold.exists_supportedFamily_eqOn_ball hW (ψ := boxMap)
    (fun z hz => by
      have := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
      exact this.trans_lt (by norm_num)) contDiff_boxMap.contDiffOn
    (fun z hz z' hz' e => by
      obtain ⟨h1, k, hk⟩ := curvedTube_inj e
      have h2 := abs_lt.1 (show |z.im| < 11 / 10 from hz)
      have h3 := abs_lt.1 (show |z'.im| < 11 / 10 from hz')
      have h4 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h5 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [h5, Int.cast_zero, add_zero] at hk
      exact Complex.ext (by linarith) (by linarith))
    (fun z _ => ((fderiv ℝ boxMap z).toContinuousLinearEquivOfDetNeZero
      (det_fderiv_boxMap_pos z).ne').bijective) (det_fderiv_boxMap_pos 0)
  obtain ⟨Ξ, hΞ, hinv⟩ := hΘ.exists_inverse
  exact ⟨Θ 1, Ξ 1, hΘ.contDiff 1, hΞ.contDiff 1, fun z => (hinv 1 z).1, fun z => (hinv 1 z).2,
    fun z => hΞ.det_fderiv_pos 1 z, fun z hz =>
      (eventually_nhdsSet_iff_forall.1 hev z (mem_closedBall_zero_iff.2 hz)).self_of_nhds⟩

/-- A diffeomorphism of the plane that carries a rectangle to the box of a slide. -/
def boxChart : ℂ → ℂ :=
  exists_boxChart.choose

/-- The inverse of the diffeomorphism `FurtherNotions.KirbySlide.boxChart`. -/
def boxCoord : ℂ → ℂ :=
  exists_boxChart.choose_spec.choose

/-- The diffeomorphism that carries a rectangle to the box of a slide is smooth. -/
theorem contDiff_boxChart : ContDiff ℝ ∞ boxChart :=
  exists_boxChart.choose_spec.choose_spec.1

/-- The inverse diffeomorphism is smooth. -/
theorem contDiff_boxCoord : ContDiff ℝ ∞ boxCoord :=
  exists_boxChart.choose_spec.choose_spec.2.1

/-- The inverse diffeomorphism is a left inverse. -/
theorem boxCoord_boxChart (z : ℂ) : boxCoord (boxChart z) = z :=
  exists_boxChart.choose_spec.choose_spec.2.2.1 z

/-- The inverse diffeomorphism is a right inverse. -/
theorem boxChart_boxCoord (z : ℂ) : boxChart (boxCoord z) = z :=
  exists_boxChart.choose_spec.choose_spec.2.2.2.1 z

/-- The inverse diffeomorphism preserves the orientation. -/
theorem det_fderiv_boxCoord_pos (z : ℂ) : 0 < (fderiv ℝ boxCoord z).det :=
  exists_boxChart.choose_spec.choose_spec.2.2.2.2.1 z

/-- On the unit disc the diffeomorphism is given by the scaled coordinates of the tube. -/
theorem boxChart_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1) : boxChart z = boxMap z :=
  exists_boxChart.choose_spec.choose_spec.2.2.2.2.2 z h

/-- The inverse diffeomorphism is injective. -/
theorem injective_boxCoord : Injective boxCoord :=
  LeftInverse.injective boxChart_boxCoord

/-- The derivative of the inverse diffeomorphism is injective everywhere. -/
theorem injective_fderiv_boxCoord (z : ℂ) : Injective (fderiv ℝ boxCoord z) :=
  ((fderiv ℝ boxCoord z).toContinuousLinearEquivOfDetNeZero
    (det_fderiv_boxCoord_pos z).ne').injective

/-- The region of the plane in which a slide takes place. -/
def slideRegion : Opens ℂ where
  carrier := boxChart ⁻¹' wideDisc 0
  is_open' := (wideDisc 0).isOpen.preimage contDiff_boxChart.continuous

/-- The inverse diffeomorphism carries the disc with two holes to the region of the slide. -/
theorem boxCoord_mem {z : ℂ} (h : z ∈ wideDisc 0) : boxCoord z ∈ slideRegion := by
  show boxChart (boxCoord z) ∈ wideDisc 0
  rwa [boxChart_boxCoord]

/-- The region of the slide contains the closed unit disc. -/
theorem closedBall_subset_slideRegion : Metric.closedBall 0 1 ⊆ (slideRegion : Set ℂ) := by
  intro z hz
  show boxChart z ∈ wideDisc 0
  rw [boxChart_of_norm_le (mem_closedBall_zero_iff.1 hz)]
  exact curvedTube_mem_wideDisc _

/-! ### The tube -/

/-- **The tube of a slide**: coordinates `(s, x)`, of period `1` in `s`, near a circle round the
right hole, on which `x = 0`. -/
def slideTube (p : ℝ × ℝ) : ℂ :=
  boxCoord (curvedTube p)

/-- The coordinates of the tube of a slide are smooth. -/
theorem contDiff_slideTube : ContDiff ℝ ∞ slideTube :=
  contDiff_boxCoord.comp contDiff_curvedTube

/-- The coordinates of the tube of a slide have the period `1` in the first variable. -/
theorem slideTube_add_one (s x : ℝ) : slideTube (s + 1, x) = slideTube (s, x) :=
  congrArg boxCoord (curvedTube_add_one s x)

/-- Two pairs of coordinates describe the same point only if they agree up to an integer in the
first variable. -/
theorem slideTube_eq_slideTube {p p' : ℝ × ℝ} (h : slideTube p = slideTube p') :
    p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k :=
  curvedTube_inj (injective_boxCoord h)

/-- The tube of a slide lies in the region of the slide. -/
theorem slideTube_mem (p : ℝ × ℝ) : slideTube p ∈ slideRegion :=
  boxCoord_mem (curvedTube_mem_wideDisc p)

/-- The coordinates of the tube of a slide are an immersion. -/
theorem injective_fderiv_slideTube (p : ℝ × ℝ) : Injective (fderiv ℝ slideTube p) := by
  have h : fderiv ℝ slideTube p = (fderiv ℝ boxCoord (curvedTube p)).comp (fderiv ℝ curvedTube p) :=
    fderiv_comp p (contDiff_boxCoord.differentiable (by simp) _)
      (contDiff_curvedTube.differentiable (by simp) p)
  rw [h]
  exact (injective_fderiv_boxCoord _).comp (injective_fderiv_curvedTube p)

/-- **The box of a slide** is a rectangle, in which the coordinates of the tube are linear. -/
theorem slideTube_of_abs_le {s x : ℝ} (hs : |s| ≤ 1 / 4) (hx : -1 ≤ x) (hx' : x ≤ 2) :
    slideTube (s, x) = (((1 / 2 - x) / 2 : ℝ) : ℂ) + ((11 / 5 * s : ℝ) : ℂ) * Complex.I := by
  set z : ℂ := (((1 / 2 - x) / 2 : ℝ) : ℂ) + ((11 / 5 * s : ℝ) : ℂ) * Complex.I with hz
  have hre : z.re = (1 / 2 - x) / 2 := by simp [hz]
  have him : z.im = 11 / 5 * s := by simp [hz]
  have hn : ‖z‖ ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx'),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have h : boxChart z = curvedTube (s, x) := by
    rw [boxChart_of_norm_le hn, boxMap, hre, him]
    ring_nf
  rw [slideTube, ← h, boxCoord_boxChart]

/-! ### The strands -/

/-- The strand before the slide: a closed curve of period `1` round the left hole. -/
def slideStrand (s : ℝ) : ℂ :=
  boxCoord (curvedStrand s)

/-- The strand before the slide is a smooth curve. -/
theorem contDiff_slideStrand : ContDiff ℝ ∞ slideStrand :=
  contDiff_boxCoord.comp contDiff_curvedStrand

/-- The strand before the slide has the period `1`. -/
theorem slideStrand_add_one (s : ℝ) : slideStrand (s + 1) = slideStrand s :=
  congrArg boxCoord (periodic_curvedStrand s)

/-- The strand before the slide runs through each of its points once in a period. -/
theorem slideStrand_eq_slideStrand {s s' : ℝ} (h : slideStrand s = slideStrand s') :
    ∃ k : ℤ, s' = s + k :=
  curvedStrand_inj (injective_boxCoord h)

/-- The inverse diffeomorphism carries a curve of nonzero speed to a curve of nonzero speed. -/
theorem deriv_boxCoord_comp_ne_zero {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {s : ℝ} (h : deriv c s ≠ 0) :
    deriv (fun s => boxCoord (c s)) s ≠ 0 := by
  have h1 := (contDiff_boxCoord.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt s
    (hc.differentiable (by simp) s).hasDerivAt
  rw [show deriv (fun s => boxCoord (c s)) s = _ from h1.deriv]
  exact (map_ne_zero_iff _ (injective_fderiv_boxCoord _)).2 h

/-- The strand before the slide has nonzero speed everywhere. -/
theorem deriv_slideStrand_ne_zero (s : ℝ) : deriv slideStrand s ≠ 0 :=
  deriv_boxCoord_comp_ne_zero contDiff_curvedStrand (deriv_curvedStrand_ne_zero s)

/-- Up to a quarter of a period from `0` the unit circle has nonnegative real part. -/
theorem re_curve_nonneg {s : ℝ} (h : |s| ≤ 1 / 4) : 0 ≤ (curve s).re := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have := Real.pi_pos
  rw [curve_re]
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

/-- In the box the strand before the slide is the line `x = 1` of the tube. -/
theorem slideTube_one {s : ℝ} (h : |s| ≤ 1 / 4) : slideTube (s, 1) = slideStrand s :=
  congrArg boxCoord (curvedTube_one (re_curve_nonneg h))

/-- The tube of a slide and its box. -/
def slideDomain : Set (ℝ × ℝ) :=
  {p | -1 < p.2 ∧ (p.2 < 1 ∨ p.2 < 2 ∧ ∃ k : ℤ, |p.1 - k| < 1 / 4)}

/-- Outside the box the strand before the slide does not meet the tube. -/
theorem slideStrand_notMem {s : ℝ} (h : ∀ k : ℤ, 1 / 4 ≤ |s - k|) :
    slideStrand s ∉ slideTube '' slideDomain := by
  rintro ⟨p, ⟨-, hp⟩, hps⟩
  obtain ⟨h1, k, hk⟩ := one_le_of_curvedTube_eq (injective_boxCoord hps)
  obtain ⟨-, k', hk'⟩ := hp.resolve_left h1.not_gt
  have h2 := h (k' - k)
  rw [hk, show s + (k : ℝ) - k' = s - ((k' - k : ℤ) : ℝ) by push_cast; ring] at hk'
  linarith

/-- The strand before the slide does not meet the part `x < 1` of the tube. -/
theorem slideStrand_ne (s : ℝ) {p : ℝ × ℝ} (h : p.2 < 1) : slideStrand s ≠ slideTube p := fun e =>
  h.not_ge (one_le_of_curvedTube_eq (injective_boxCoord e.symm)).1

/-- The strand before the slide lies in the region of the slide. -/
theorem slideStrand_mem (s : ℝ) : slideStrand s ∈ slideRegion :=
  boxCoord_mem (curvedStrand_mem_wideDisc s)

/-- The strand after the slide: a closed curve of period `1` that runs once round the tube, between
a cap and a cup in the box, and then along the strand before the slide. -/
def slideLoop (s : ℝ) : ℂ :=
  boxCoord (curvedLoop s)

/-- The strand after the slide is a smooth curve. -/
theorem contDiff_slideLoop : ContDiff ℝ ∞ slideLoop :=
  contDiff_boxCoord.comp contDiff_curvedLoop

/-- The strand after the slide has the period `1`. -/
theorem slideLoop_add_one (s : ℝ) : slideLoop (s + 1) = slideLoop s :=
  congrArg boxCoord (periodic_curvedLoop s)

/-- The strand after the slide runs through each of its points once in a period. -/
theorem slideLoop_eq_slideLoop {s s' : ℝ} (h : slideLoop s = slideLoop s') :
    ∃ k : ℤ, s' = s + k :=
  curvedLoop_inj (injective_boxCoord h)

/-- The strand after the slide has nonzero speed everywhere. -/
theorem deriv_slideLoop_ne_zero (s : ℝ) : deriv slideLoop s ≠ 0 :=
  deriv_boxCoord_comp_ne_zero contDiff_curvedLoop (deriv_curvedLoop_ne_zero s)

/-- In the first four sevenths of a period the strand after the slide runs once round the tube. -/
theorem slideLoop_arc {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1) :
    slideLoop (4 * σ / 7) = slideTube (slideArc σ) :=
  congrArg boxCoord (curvedLoop_arc h)

/-- In the last three sevenths of a period the strand after the slide runs along the strand before
it. -/
theorem slideLoop_strand {σ : ℝ} (h : σ ∈ Icc (1 : ℝ) (7 / 4)) :
    slideLoop (4 * σ / 7) = slideStrand (σ - 7 / 8) :=
  congrArg boxCoord (curvedLoop_strand h)

/-- The strand after the slide does not meet the part `x < 1 / 2` of the tube. -/
theorem slideLoop_ne (s : ℝ) {p : ℝ × ℝ} (h : p.2 < 1 / 2) : slideLoop s ≠ slideTube p := fun e =>
  ((norm_curvedTube_sub_three p).1 h).not_ge
    (injective_boxCoord e ▸ (norm_curvedLoop s).2.2)

/-- The strand after the slide lies in the region of the slide. -/
theorem slideLoop_mem (s : ℝ) : slideLoop s ∈ slideRegion := by
  obtain ⟨h1, h2, h3⟩ := norm_curvedLoop s
  exact boxCoord_mem ⟨by linarith, by linarith, by linarith⟩

end FurtherNotions.KirbySlide

end

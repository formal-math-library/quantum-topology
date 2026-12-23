/-
The plane chart about the middle of the tube.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Forms

/-!
# The plane chart

`neckPoint` maps the plane disc of squared radius `8/5` onto the part `bump > 3/5` of the
plane of the slice; there `1 - bump` is a quarter of the squared radius, and `neckCoord` is the
inverse.

## Main results

* `Lasagna.TwistModel.bump_neckPoint`, `Lasagna.TwistModel.neckPoint_neckCoord`.
* `Lasagna.TwistModel.det_fderiv_neckPoint_pos`: the chart is positive.
* `Lasagna.TwistModel.neckBump_neckPoint`: the narrowed bump in the chart.
-/

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Lasagna.TwistModel

/-- The square of the radius at a point of the chart. -/
def neckLevel (y : ℂ) : ℝ := 53 / 40 + 43 / 200 * (y.re / 2)

/-- The cosine of half the angle there. -/
def neckCos (y : ℂ) : ℝ := y.im / 2 / Real.sqrt (1 - (y.re / 2) ^ 2)

theorem neckPoint_def (y : ℂ) : neckPoint y = (Real.sqrt (neckLevel y) : ℂ) *
    ⟨2 * neckCos y ^ 2 - 1, -(2 * neckCos y * Real.sqrt (1 - neckCos y ^ 2))⟩ := rfl

theorem sq_re_add_sq_im {y : ℂ} : y.re ^ 2 + y.im ^ 2 = ‖y‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

variable {y : ℂ} (hy : ‖y‖ < 3 / 2)

include hy

theorem neck_bounds : 1 < neckLevel y ∧ neckLevel y < 2 ∧ 0 < 1 - (y.re / 2) ^ 2 ∧
    0 < 1 - neckCos y ^ 2 := by
  have hs := sq_re_add_sq_im (y := y)
  have hn : ‖y‖ ^ 2 < 9 / 4 := by nlinarith [norm_nonneg y]
  have h1 : 0 < 1 - (y.re / 2) ^ 2 := by nlinarith [sq_nonneg y.im]
  refine ⟨?_, ?_, h1, ?_⟩
  · unfold neckLevel
    nlinarith [abs_le.1 (Complex.abs_re_le_norm y)]
  · unfold neckLevel
    nlinarith [abs_le.1 (Complex.abs_re_le_norm y)]
  · rw [sub_pos, neckCos, div_pow, Real.sq_sqrt h1.le, div_lt_one h1]
    nlinarith

theorem norm_sq_neckPoint : ‖neckPoint y‖ ^ 2 = neckLevel y := by
  obtain ⟨hl, -, -, hc⟩ := neck_bounds hy
  rw [neckPoint_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith), Complex.sq_norm, Complex.normSq_mk]
  linear_combination (4 * neckCos y ^ 2 * neckLevel y) * Real.mul_self_sqrt hc.le

theorem norm_neckPoint : ‖neckPoint y‖ = Real.sqrt (neckLevel y) := by
  rw [← norm_sq_neckPoint hy, Real.sqrt_sq (norm_nonneg _)]

theorem re_neckPoint : (neckPoint y).re = ‖neckPoint y‖ * (2 * neckCos y ^ 2 - 1) := by
  rw [norm_neckPoint hy, neckPoint_def]
  simp

theorem im_neckPoint :
    (neckPoint y).im = -(‖neckPoint y‖ * (2 * neckCos y * Real.sqrt (1 - neckCos y ^ 2))) := by
  rw [norm_neckPoint hy, neckPoint_def]
  simp

theorem neckCoord_neckPoint : neckCoord (neckPoint y) = y := by
  obtain ⟨hl, -, h1, hc⟩ := neck_bounds hy
  have hn : 0 < ‖neckPoint y‖ := by rw [norm_neckPoint hy]; exact Real.sqrt_pos.2 (by linarith)
  have ha : (‖neckPoint y‖ ^ 2 - 53 / 40) / (43 / 200) = y.re / 2 := by
    rw [norm_sq_neckPoint hy, neckLevel]; ring
  have hroot : Real.sqrt (2 * ‖neckPoint y‖ * (‖neckPoint y‖ - (neckPoint y).re)) =
      2 * ‖neckPoint y‖ * Real.sqrt (1 - neckCos y ^ 2) := by
    rw [re_neckPoint hy, show 2 * ‖neckPoint y‖ * (‖neckPoint y‖ -
      ‖neckPoint y‖ * (2 * neckCos y ^ 2 - 1)) = (2 * ‖neckPoint y‖) ^ 2 * (1 - neckCos y ^ 2) by
        ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  apply Complex.ext
  · simp only [neckCoord]
    rw [ha]; ring
  · simp only [neckCoord]
    rw [ha, hroot, im_neckPoint hy, neg_neg]
    have hq := (Real.sqrt_pos.2 hc).ne'
    have hcy : 2 * Real.sqrt (1 - (y.re / 2) ^ 2) * neckCos y = y.im := by
      have hq1 := (Real.sqrt_pos.2 h1).ne'
      rw [neckCos]
      set e := Real.sqrt (1 - (y.re / 2) ^ 2)
      field_simp
    calc _ = 2 * Real.sqrt (1 - (y.re / 2) ^ 2) * neckCos y := by field_simp
      _ = y.im := hcy

theorem contDiffAt_neckPoint : ContDiffAt ℝ ∞ neckPoint y := by
  obtain ⟨hl, -, h1, hc⟩ := neck_bounds hy
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ => z.re / 2) y :=
    Complex.reCLM.contDiff.contDiffAt.div_const 2
  have hC : ContDiffAt ℝ ∞ neckCos y :=
    (Complex.imCLM.contDiff.contDiffAt.div_const 2).div
      ((contDiffAt_const.sub (hre.pow 2)).sqrt h1.ne') (Real.sqrt_pos.2 h1).ne'
  have hL : ContDiffAt ℝ ∞ neckLevel y := contDiffAt_const.add (contDiffAt_const.mul hre)
  have e : neckPoint = fun z => (Real.sqrt (neckLevel z) : ℂ) *
      Complex.equivRealProdCLM.symm (2 * neckCos z ^ 2 - 1,
        -(2 * neckCos z * Real.sqrt (1 - neckCos z ^ 2))) := funext fun z => by
    rw [neckPoint_def]; rfl
  rw [e]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hL.sqrt (by linarith : (0:ℝ) < _).ne')).mul
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp y
      (((contDiffAt_const.mul (hC.pow 2)).sub contDiffAt_const).prodMk
        (((contDiffAt_const.mul hC).mul ((contDiffAt_const.sub (hC.pow 2)).sqrt hc.ne')).neg)))

omit hy

/-- In the chart `1 - bump` is a quarter of the squared radius. -/
theorem bump_neckPoint (hy : ‖y‖ ^ 2 ≤ 8 / 5) : bump (neckPoint y) = 1 - ‖y‖ ^ 2 / 4 := by
  have hy' : ‖y‖ < 3 / 2 := by nlinarith [norm_nonneg y]
  obtain ⟨hl, -, h1, -⟩ := neck_bounds hy'
  have hv : 3 / 5 ≤ 1 - (y.re / 2) ^ 2 := by
    nlinarith [sq_re_add_sq_im (y := y), sq_nonneg y.im, norm_nonneg y]
  have hd : dip (neckLevel y) = 1 - (y.re / 2) ^ 2 := by
    have e : (neckLevel y - 53 / 40) / (43 / 200) = y.re / 2 := by rw [neckLevel]; ring
    rw [dip, e, capFun, rise_eq_one (by norm_num) (by linarith), mul_one]
  have hn : 0 < ‖neckPoint y‖ := by rw [norm_neckPoint hy']; exact Real.sqrt_pos.2 (by linarith)
  rw [bump_eq (by rw [norm_sq_neckPoint hy']; linarith), re_neckPoint hy', norm_sq_neckPoint hy',
    hd]
  have hC : neckCos y ^ 2 * (1 - (y.re / 2) ^ 2) = y.im ^ 2 / 4 := by
    rw [neckCos, div_pow, Real.sq_sqrt h1.le, div_mul_cancel₀ _ h1.ne']
    ring
  have e : (‖neckPoint y‖ - ‖neckPoint y‖ * (2 * neckCos y ^ 2 - 1)) / (2 * ‖neckPoint y‖) =
      1 - neckCos y ^ 2 := by
    field_simp
    ring
  rw [e]
  linear_combination (-1 : ℝ) * hC - (1 / 4 : ℝ) * sq_re_add_sq_im (y := y)

/-- The part `bump > 3/5` is in the chart. -/
theorem neckPoint_neckCoord {w : ℂ} (hw : 3 / 5 < bump w) :
    neckPoint (neckCoord w) = w ∧ ‖neckCoord w‖ ^ 2 = 4 * (1 - bump w) ∧
      ‖neckCoord w‖ ^ 2 < 8 / 5 := by
  obtain ⟨u1, u2⟩ := mem_band_of_bump_ne_zero (show bump w ≠ 0 by linarith)
  set u := ‖w‖ ^ 2 with hu
  set n := ‖w‖ with hn
  have hn0 : 0 < n := by nlinarith [norm_nonneg w]
  set a := (u - 53 / 40) / (43 / 200) with ha
  set c2 := (n - w.re) / (2 * n) with hc2
  have hb : bump w = dip u * c2 := bump_eq (by linarith)
  have hre := abs_le.1 (Complex.abs_re_le_norm w)
  have hc2' : c2 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  obtain ⟨hd0, hd1⟩ := dip_mem_Icc u
  have hdip : dip u = capFun (1 - a ^ 2) := rfl
  have hv : 3 / 5 ≤ 1 - a ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have : dip u ≤ 3 / 5 := by
      rw [hdip, capFun]
      rcases le_or_gt (1 - a ^ 2) 0 with h0 | h0
      · rw [rise_eq_zero (by norm_num) h0]; norm_num
      · exact (mul_le_of_le_one_right h0.le rise_mem_Icc.2).trans hlt.le
    nlinarith [hc2'.1, hc2'.2]
  have hd : dip u = 1 - a ^ 2 := by
    rw [hdip, capFun, rise_eq_one (by norm_num) (by linarith), mul_one]
  have hc2p : 0 < c2 := by
    refine lt_of_le_of_ne hc2'.1 fun e => ?_
    rw [hb, ← e, mul_zero] at hw
    linarith
  have hnre : 0 < n - w.re := by
    have h := mul_pos hc2p (show 0 < 2 * n by linarith)
    rwa [hc2, div_mul_cancel₀ _ (by linarith : 2 * n ≠ 0)] at h
  set C := -w.im / Real.sqrt (2 * n * (n - w.re)) with hC
  have hCsq : C ^ 2 = 1 - c2 := by
    rw [hC, hc2, div_pow, Real.sq_sqrt (by positivity)]
    have hns : w.re ^ 2 + w.im ^ 2 = n ^ 2 := sq_re_add_sq_im
    field_simp
    linear_combination hns
  have hy : neckCoord w = ⟨2 * a, 2 * Real.sqrt (1 - a ^ 2) * C⟩ := rfl
  have hsq : ‖neckCoord w‖ ^ 2 = 4 * (1 - bump w) := by
    rw [hy, Complex.sq_norm, Complex.normSq_mk, hb, hd]
    linear_combination (4 * C ^ 2) * Real.mul_self_sqrt (by linarith : (0:ℝ) ≤ 1 - a ^ 2) +
      (4 * (1 - a ^ 2)) * hCsq
  have hsmall : ‖neckCoord w‖ ^ 2 < 8 / 5 := by rw [hsq]; linarith
  refine ⟨?_, hsq, hsmall⟩
  have hlev : neckLevel (neckCoord w) = u := by rw [hy, neckLevel, ha]; ring
  have hcos : neckCos (neckCoord w) = C := by
    have h0 := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 - a ^ 2)).ne'
    rw [hy, neckCos, show (2 * a / 2) ^ 2 = a ^ 2 by ring]
    field_simp
  have hroot : Real.sqrt (1 - C ^ 2) = Real.sqrt (2 * n * (n - w.re)) / (2 * n) := by
    rw [hCsq, hc2, sub_sub_cancel, ← Real.sqrt_sq (show 0 ≤ 2 * n by linarith),
      ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (show 0 ≤ 2 * n by linarith)]
    congr 1
    field_simp
  rw [neckPoint_def, hlev, hcos, hu, Real.sqrt_sq hn0.le]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hCsq, hc2]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hroot]
    rw [hC]
    have := (Real.sqrt_pos.2 (show 0 < 2 * n * (n - w.re) by positivity)).ne'
    field_simp

theorem contDiffAt_neckCoord_of {w : ℂ} (hre : w.re < ‖w‖)
    (ha : ((‖w‖ ^ 2 - 53 / 40) / (43 / 200)) ^ 2 < 1) : ContDiffAt ℝ ∞ neckCoord w := by
  have hn : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun e => ?_
    rw [e] at hre
    simp at hre
  have hN : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) w := contDiffAt_norm ℝ (norm_pos_iff.1 hn)
  have hA : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ ^ 2 - 53 / 40) / (43 / 200)) w :=
    ((hN.pow 2).sub contDiffAt_const).div_const _
  have e : neckCoord = fun z => Complex.equivRealProdCLM.symm
      (2 * ((‖z‖ ^ 2 - 53 / 40) / (43 / 200)),
        2 * Real.sqrt (1 - ((‖z‖ ^ 2 - 53 / 40) / (43 / 200)) ^ 2) *
          (-z.im / Real.sqrt (2 * ‖z‖ * (‖z‖ - z.re)))) := rfl
  rw [e]
  have hp : (0 : ℝ) < 2 * ‖w‖ * (‖w‖ - w.re) := mul_pos (by linarith) (sub_pos.2 hre)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
    ((contDiffAt_const.mul hA).prodMk ((contDiffAt_const.mul
      ((contDiffAt_const.sub (hA.pow 2)).sqrt (sub_pos.2 ha).ne')).mul
        ((Complex.imCLM.contDiff.contDiffAt.neg).div
          (((contDiffAt_const.mul hN).mul (hN.sub Complex.reCLM.contDiff.contDiffAt)).sqrt hp.ne')
          (Real.sqrt_pos.2 hp).ne')))

theorem contDiffAt_neckCoord_neckPoint (hy : ‖y‖ < 3 / 2) :
    ContDiffAt ℝ ∞ neckCoord (neckPoint y) := by
  obtain ⟨hl, -, h1, hc⟩ := neck_bounds hy
  refine contDiffAt_neckCoord_of ?_ ?_
  · have hn : 0 < ‖neckPoint y‖ := by rw [norm_neckPoint hy]; exact Real.sqrt_pos.2 (by linarith)
    rw [re_neckPoint hy]
    nlinarith [mul_pos hn hc]
  · rw [norm_sq_neckPoint hy, neckLevel]
    ring_nf at h1 ⊢
    linarith

theorem contDiffAt_neckCoord {w : ℂ} (hw : 3 / 5 < bump w) : ContDiffAt ℝ ∞ neckCoord w := by
  obtain ⟨hp, -, hs⟩ := neckPoint_neckCoord hw
  rw [← hp]
  exact contDiffAt_neckCoord_neckPoint (by nlinarith [norm_nonneg (neckCoord w)])

/-- The chart is positive. -/
theorem det_fderiv_neckPoint_pos (hy : ‖y‖ < 3 / 2) : 0 < (fderiv ℝ neckPoint y).det := by
  set S := ball (0 : ℂ) (3 / 2)
  have hne : ∀ z ∈ S, (fderiv ℝ neckPoint z).det ≠ 0 := fun z hz => by
    have hz' : ‖z‖ < 3 / 2 := mem_ball_zero_iff.1 hz
    intro h0
    have hd := ((contDiffAt_neckPoint hz').differentiableAt (by simp)).hasFDerivAt
    have hw := contDiffAt_neckCoord_neckPoint hz'
    have hid : HasFDerivAt (fun x => neckCoord (neckPoint x))
        (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun x hx =>
        neckCoord_neckPoint (mem_ball_zero_iff.1 hx))
    have hcomp := ((hw.differentiableAt (by simp)).hasFDerivAt.comp z hd).unique hid
    have := congrArg ContinuousLinearMap.det hcomp
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det] at this
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at this
    rw [show LinearMap.det (fderiv ℝ neckPoint z : ℂ →ₗ[ℝ] ℂ) = 0 from h0, mul_zero] at this
    simp at this
  by_contra hneg
  rw [not_lt] at hneg
  have hsm : ContDiffOn ℝ ∞ neckPoint S := fun z hz =>
    (contDiffAt_neckPoint (mem_ball_zero_iff.1 hz)).contDiffWithinAt
  have hcont : ContinuousOn (fun z => (fderiv ℝ neckPoint z).det) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hsm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have h0 : 0 < (fderiv ℝ neckPoint 0).det := by
    have hd :=
      ((contDiffAt_neckPoint (y := 0) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    set L := fderiv ℝ neckPoint 0
    have hh : Real.sqrt (53 / 40) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hx : HasDerivAt (fun t : ℝ => neckPoint (t : ℂ))
        (((43 / 400) / (2 * Real.sqrt (53 / 40)) : ℝ) * (⟨-1, 0⟩ : ℂ)) 0 := by
      have e : (fun t : ℝ => neckPoint (t : ℂ)) =
          fun t => (Real.sqrt (53 / 40 + 43 / 200 * (t / 2)) : ℂ) * ⟨-1, 0⟩ := funext fun t => by
        rw [neckPoint_def]; simp [neckLevel, neckCos]
      rw [e]
      refine (HasDerivAt.ofReal_comp ?_).mul_const _
      have := ((((hasDerivAt_id (0:ℝ)).div_const 2).const_mul (43/200)).const_add (53/40)).sqrt
        (by norm_num)
      refine this.congr_deriv ?_
      simp
      ring
    have hy' : HasDerivAt (fun t : ℝ => neckPoint (t * Complex.I))
        ((Real.sqrt (53 / 40) : ℂ) * ⟨0, -1⟩) 0 := by
      have hc : HasDerivAt (fun t : ℝ => 2 * (t / 2) ^ 2 - 1) 0 0 := by
        simpa using ((((hasDerivAt_id (0:ℝ)).div_const 2).pow 2).const_mul 2).sub_const 1
      have hs : HasDerivAt (fun t : ℝ => -(2 * (t / 2) * Real.sqrt (1 - (t / 2) ^ 2))) (-1) 0 := by
        have := (((((hasDerivAt_id (0:ℝ)).div_const 2).const_mul 2).mul
          (((((hasDerivAt_id (0:ℝ)).div_const 2).pow 2).const_sub 1).sqrt (by norm_num)))).neg
        refine this.congr_deriv ?_
        simp
      have e : (fun t : ℝ => neckPoint (t * Complex.I)) = fun t =>
          (Real.sqrt (53 / 40) : ℂ) * Complex.equivRealProdCLM.symm (2 * (t / 2) ^ 2 - 1,
            -(2 * (t / 2) * Real.sqrt (1 - (t / 2) ^ 2))) := funext fun t => by
        rw [neckPoint_def]; simp [neckLevel, neckCos]; rfl
      rw [e]
      have := (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (0:ℝ) (hc.prodMk hs)).const_mul (Real.sqrt (53 / 40) : ℂ)
      exact this.congr_deriv rfl
    have ex : L 1 = _ := ((hd.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).ofReal_comp)
      (by simp)).congr_deriv (by simp)).unique hx
    have ey : L Complex.I = _ := ((hd.comp_hasDerivAt_of_eq (0:ℝ)
      (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const Complex.I) (by simp)).congr_deriv
        (by simp)).unique hy'
    obtain ⟨c, hc, ex'⟩ : ∃ c : ℝ, 0 < c ∧ L 1 = (c : ℂ) * ⟨-1, 0⟩ := ⟨_, by positivity, ex⟩
    obtain ⟨e, he, ey'⟩ : ∃ e : ℝ, 0 < e ∧ L Complex.I = (e : ℂ) * ⟨0, -1⟩ :=
      ⟨_, by positivity, ey⟩
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one, ex', ey']
    simp
    positivity
  obtain ⟨z, hz, hz0⟩ := (convex_ball (0:ℂ) (3/2)).isPreconnected.intermediate_value
    (mem_ball_zero_iff.2 hy) (mem_ball_self (by norm_num)) hcont ⟨hneg, h0.le⟩
  exact hne z hz hz0

theorem neckBump_neckPoint (hy : ‖y‖ ^ 2 ≤ 8 / 5) :
    neckBump (neckPoint y) = capFun (1 - 4 * ‖y‖ ^ 2) := by
  rw [neckBump, bump_neckPoint hy]
  congr 1
  ring

theorem neckBump_eq_zero {w : ℂ} (h : bump w ≤ 15 / 16) : neckBump w = 0 := by
  rw [neckBump, capFun, rise_eq_zero (by norm_num) (by linarith), mul_zero]

theorem contDiff_neckBump : ContDiff ℝ ∞ neckBump :=
  (contDiff_id.mul contDiff_rise).comp ((contDiff_const.mul contDiff_bump).sub contDiff_const)

theorem neckBump_mem_Icc (w : ℂ) : neckBump w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := bump_mem_Icc w
  rcases le_or_gt (16 * bump w - 15) 0 with h | h
  · rw [neckBump_eq_zero (by linarith)]; norm_num
  · obtain ⟨c, d⟩ := rise_mem_Icc (a := 0) (w := 3 / 5) (u := 16 * bump w - 15)
    rw [neckBump, capFun]
    exact ⟨by positivity, mul_le_one₀ (by linarith) c d⟩

theorem neckBump_eq_one_iff {w : ℂ} : neckBump w = 1 ↔ bump w = 1 := by
  obtain ⟨a, b⟩ := bump_mem_Icc w
  constructor
  · intro h
    rcases le_or_gt (16 * bump w - 15) 0 with h' | h'
    · rw [neckBump_eq_zero (by linarith)] at h; norm_num at h
    · rw [neckBump, capFun] at h
      have := (mul_le_of_le_one_right h'.le
        (rise_mem_Icc (a := 0) (w := 3 / 5) (u := 16 * bump w - 15)).2)
      linarith
  · intro h
    rw [neckBump, capFun, h, rise_eq_one (by norm_num) (by norm_num)]
    norm_num

/-- The narrowed bump has one critical value above zero. -/
theorem fderiv_neckBump_ne_zero {w : ℂ} (h0 : neckBump w ≠ 0) (h1 : neckBump w ≠ 1) :
    fderiv ℝ neckBump w ≠ 0 := by
  set t := 16 * bump w - 15 with ht
  have htp : 0 < t := by
    by_contra hc
    exact h0 (neckBump_eq_zero (by linarith))
  have hr : 0 < rise 0 (3 / 5) t :=
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))
  have hd : HasDerivAt capFun (1 * rise 0 (3 / 5) t + t * deriv (rise 0 (3 / 5)) t) t :=
    (hasDerivAt_id t).mul ((contDiff_rise.differentiable (by simp) t).hasDerivAt)
  have hpos : 0 < 1 * rise 0 (3 / 5) t + t * deriv (rise 0 (3 / 5)) t := by
    have := mul_nonneg htp.le (deriv_rise_nonneg (a := 0) (u := t) (by norm_num : (0:ℝ) < 3 / 5))
    linarith
  have hb : HasFDerivAt (fun z => 16 * bump z - 15) ((16 : ℝ) • fderiv ℝ bump w) w :=
    ((contDiff_bump.differentiable (by simp) w).hasFDerivAt.const_mul 16).sub_const 15
  have hne := fderiv_bump_ne_zero (show bump w ≠ 0 by linarith)
    (fun e => h1 (neckBump_eq_one_iff.2 e))
  rw [show fderiv ℝ neckBump w = _ from (hd.comp_hasFDerivAt_of_eq w hb rfl).fderiv]
  exact smul_ne_zero hpos.ne' (smul_ne_zero (by norm_num) hne)

end Lasagna.TwistModel

end

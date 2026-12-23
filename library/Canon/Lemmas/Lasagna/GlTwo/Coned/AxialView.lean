/-
The straightened view of a concentric ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading
import Canon.Lemmas.Lasagna.GlTwo.Reading.SkyFrame
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The straightened view of a concentric ball

The model of space-time in the ball sees the centre at a height `centreHeight < 0` of the time
axis.  Its scaling by `r⁻¹`, straightened round that place, is axially symmetric: a positive
multiple of the mirror of space and a height, which is negative just above the place.  So it gives
a point of space for each of its directions that goes down, and these are near `0` only in narrow
cones over the place.

## Main definitions and results

* `Lasagna.GlTwo.centreHeight`: the height of the place.
* `Lasagna.GlTwo.viewSide`, `Lasagna.GlTwo.viewDown`, `Lasagna.GlTwo.viewVec`: the view.
* `Lasagna.GlTwo.straight_viewChart`: it is the straightened scaled model.
* `Lasagna.GlTwo.viewSpot`, `Lasagna.GlTwo.inv_norm_smul_viewVec`: its directions as points of
  space.
* `Lasagna.GlTwo.exists_axialBounds`: the cones.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The height at which the model of space-time sees the centre of the ball. -/
def centreHeight : ℝ := (exists_pressTime_eq (s := -1) (by norm_num)).choose

theorem centreHeight_neg : centreHeight < 0 :=
  (exists_pressTime_eq (s := -1) (by norm_num)).choose_spec.1

theorem pressTime_centreHeight : pressTime centreHeight = -1 :=
  (exists_pressTime_eq (s := -1) (by norm_num)).choose_spec.2

/-- The rate of the pressed time at that height. -/
def centreRate : ℝ := deriv pressTime centreHeight

theorem centreRate_pos : 0 < centreRate := by
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_pressTime centreHeight_neg
  rwa [centreRate, hd.deriv]

/-- The denominator of the model. -/
def modelDenom (z : R3 × ℝ) : ℝ := ‖z.1‖ ^ 2 + (pressTime z.2 - 1) ^ 2

theorem one_le_modelDenom (z : R3 × ℝ) : 1 ≤ modelDenom z := by
  have := pressTime_nonpos z.2
  unfold modelDenom
  nlinarith [sq_nonneg ‖z.1‖]

theorem contDiff_modelDenom : ContDiff ℝ ∞ modelDenom :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add
    (((contDiff_pressTime.comp contDiff_snd).sub contDiff_const).pow 2)

/-- The height in the model. -/
def modelDown (z : R3 × ℝ) : ℝ := (‖z.1‖ ^ 2 + pressTime z.2 ^ 2 - 1) / modelDenom z

theorem contDiff_modelDown : ContDiff ℝ ∞ modelDown :=
  ((((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_pressTime.comp contDiff_snd).pow 2)).sub
    contDiff_const).div contDiff_modelDenom fun z =>
      (zero_lt_one.trans_le (one_le_modelDenom z)).ne'

/-- The coordinates of the model. -/
theorem spaceToBall_eq (z : R3 × ℝ) :
    spaceToBall z = spaceTime.symm ((2 / modelDenom z) • Knot.mirrorMap z.1, modelDown z) := by
  have hD := norm_spaceTime_symm_sub_pole_sq (Knot.mirrorMap z.1, pressTime z.2)
  simp only [norm_mirrorMap] at hD
  have h0 : modelDenom z ≠ 0 := (zero_lt_one.trans_le (one_le_modelDenom z)).ne'
  rw [spaceToBall, lowerToBall, TopManifold.inversion, neg_neg, ← sub_eq_add_neg, hD,
    spaceTime_symm_apply, spaceTime_symm_apply]
  ext i
  unfold modelDown modelDenom at *
  fin_cases i <;> simp [Pole.pole] <;> field_simp <;> ring

theorem spaceToBall_centre : spaceToBall ((0 : R3), centreHeight) = 0 := by
  rw [spaceToBall_eq]
  simp [modelDown, pressTime_centreHeight, ← Prod.zero_eq_mk]

/-- The model at the place, to first order. -/
theorem hasFDerivAt_spaceToBall_centre (a : R3) (b : ℝ) :
    fderiv ℝ spaceToBall ((0 : R3), centreHeight) (a, b) =
      spaceTime.symm ((1 / 2 : ℝ) • Knot.mirrorMap a, -(centreRate / 2) * b) := by
  have hline : HasDerivAt (fun s : ℝ => (s • a, centreHeight + s * b)) (a, b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add centreHeight)
  have h1 := ((contDiff_spaceToBall.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (y := ((0 : R3), centreHeight)) (by simp)
  have hD : HasDerivAt (fun s : ℝ => modelDenom (s • a, centreHeight + s * b))
      (2 * (-1 - 1) * (centreRate * b)) 0 := by
    have hp : HasDerivAt (fun s : ℝ => pressTime (centreHeight + s * b)) (centreRate * b) 0 :=
      ((contDiff_pressTime.differentiable (by simp) centreHeight).hasDerivAt.comp_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add centreHeight) (by simp)).congr_deriv
        (by simp [centreRate])
    have hn : HasDerivAt (fun s : ℝ => ‖s • a‖ ^ 2) 0 0 := by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖a‖ ^ 2)
    exact (hn.add ((hp.sub_const 1).pow 2)).congr_deriv (by simp [pressTime_centreHeight])
  have hN : HasDerivAt (fun s : ℝ => modelDown (s • a, centreHeight + s * b))
      (-(centreRate / 2) * b) 0 := by
    have hp : HasDerivAt (fun s : ℝ => pressTime (centreHeight + s * b)) (centreRate * b) 0 :=
      ((contDiff_pressTime.differentiable (by simp) centreHeight).hasDerivAt.comp_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add centreHeight) (by simp)).congr_deriv
        (by simp [centreRate])
    have hn : HasDerivAt (fun s : ℝ => ‖s • a‖ ^ 2) 0 0 := by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖a‖ ^ 2)
    refine (((hn.add (hp.pow 2)).sub_const 1).div hD
      (zero_lt_one.trans_le (one_le_modelDenom _)).ne').congr_deriv ?_
    simp [modelDenom, pressTime_centreHeight]
    ring
  have hS : HasDerivAt (fun s : ℝ => (2 / modelDenom (s • a, centreHeight + s * b) * s) •
      Knot.mirrorMap a) ((1 / 2 : ℝ) • Knot.mirrorMap a) 0 :=
    ((((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hD
      (zero_lt_one.trans_le (one_le_modelDenom _)).ne').mul (hasDerivAt_id 0)).congr_deriv (by
        simp [modelDenom, pressTime_centreHeight]; norm_num)).smul_const _
  have h2 : HasDerivAt (fun s : ℝ => spaceToBall (s • a, centreHeight + s * b))
      (spaceTime.symm ((1 / 2 : ℝ) • Knot.mirrorMap a, -(centreRate / 2) * b)) 0 :=
    (spaceTime.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hS.prodMk hN)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [spaceToBall_eq, map_smul, smul_smul])
  exact h1.unique h2

/-! ### The straightened view -/

variable (r ρ : ℝ)

/-- The scaled model round the place. -/
def viewChart (v : E4) : E4 := r⁻¹ • spaceToBall (((0 : R3), centreHeight) + spaceTime v)

theorem contDiff_viewChart : ContDiff ℝ ∞ (viewChart r) :=
  (contDiff_spaceToBall.comp (contDiff_const.add spaceTime.contDiff)).const_smul r⁻¹

theorem viewChart_zero : viewChart r 0 = 0 := by
  simp [viewChart, spaceToBall_centre]

theorem linearPart_viewChart (p : ℝ) (z : R3 × ℝ) :
    linearPart (fun x : ℝ × E4 => viewChart r x.2) p (spaceTime.symm z) =
      spaceTime.symm ((1 / (2 * r)) • Knot.mirrorMap z.1, -(centreRate / (2 * r)) * z.2) := by
  have h : HasFDerivAt (fun x : ℝ × E4 => viewChart r x.2)
      ((r⁻¹ • (fderiv ℝ spaceToBall ((0 : R3), centreHeight)).comp
        (spaceTime : E4 →L[ℝ] R3 × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ E4)) (p, 0) :=
    HasFDerivAt.comp (g := fun v : E4 => r⁻¹ • spaceToBall (((0 : R3), centreHeight) + spaceTime v))
      (f := fun x : ℝ × E4 => x.2) (p, (0 : E4))
      ((HasFDerivAt.comp (g := spaceToBall) (0 : E4)
      (f := fun v : E4 => ((0 : R3), centreHeight) + spaceTime v)
      (show HasFDerivAt spaceToBall (fderiv ℝ spaceToBall ((0 : R3), centreHeight))
        (((0 : R3), centreHeight) + spaceTime 0) by
          simpa using ((contDiff_spaceToBall.differentiable (by simp)) _).hasFDerivAt)
      (spaceTime.hasFDerivAt.const_add ((0 : R3), centreHeight))).const_smul r⁻¹)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, (0 : E4))))
  rw [linearPart, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_snd', smul_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [show z = (z.1, z.2) from rfl, hasFDerivAt_spaceToBall_centre, ← map_smul, Prod.smul_mk,
    smul_smul, smul_eq_mul]
  congr 1
  ext <;> simp <;> ring

/-- The weight of the scaled model in the blend with its linear part. -/
def viewWeight (z : R3 × ℝ) : ℝ :=
  straightWeight (fun _ : ℝ => ρ) ((0 : ℝ), spaceTime.symm (z - ((0 : R3), centreHeight)))

/-- The factor of the mirror of space in the view. -/
def viewSide (z : R3 × ℝ) : ℝ :=
  (1 - viewWeight ρ z) / (2 * r) + viewWeight ρ z * (2 / (r * modelDenom z))

/-- The height in the view. -/
def viewDown (z : R3 × ℝ) : ℝ :=
  (1 - viewWeight ρ z) * (-(centreRate / (2 * r)) * (z.2 - centreHeight)) +
    viewWeight ρ z * (modelDown z / r)

/-- The straightened view. -/
def viewVec (z : R3 × ℝ) : E4 :=
  spaceTime.symm (viewSide r ρ z • Knot.mirrorMap z.1, viewDown r ρ z)

/-- **It is the straightened scaled model.** -/
theorem straight_viewChart (p : ℝ) (z : R3 × ℝ) :
    straight (fun x : ℝ × E4 => viewChart r x.2) (fun _ => ρ)
      (p, spaceTime.symm (z - ((0 : R3), centreHeight))) = viewVec r ρ z := by
  have hw : straightWeight (fun _ : ℝ => ρ) (p, spaceTime.symm (z - ((0 : R3), centreHeight))) =
      viewWeight ρ z := rfl
  rw [straight, hw, linearPart_viewChart]
  simp only [viewChart, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, spaceToBall_eq,
    ← map_smul, ← map_sub, ← map_add, viewVec]
  congr 1
  simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
    sub_zero, viewSide, viewDown]
  refine Prod.ext ?_ ?_
  · simp only [map_smul]
    module
  · ring

variable {r ρ}

theorem viewWeight_mem (z : R3 × ℝ) : viewWeight ρ z ∈ Icc (0 : ℝ) 1 :=
  straightWeight_mem _ _

/-- Near the place the view is linear. -/
theorem viewWeight_of_le (hρ : 0 < ρ) {z : R3 × ℝ}
    (h : 4 * ‖z - ((0 : R3), centreHeight)‖ ≤ ρ) : viewWeight ρ z = 0 :=
  straightWeight_of_le (q := ((0 : ℝ), _)) hρ (by
    show 2 * ‖spaceTime.symm _‖ ≤ ρ
    linarith [norm_spaceTime_symm_le (z - ((0 : R3), centreHeight))])

/-- Away from the place the view is the scaled model. -/
theorem viewWeight_of_ge (hρ : 0 < ρ) {z : R3 × ℝ}
    (h : ρ ≤ ‖spaceTime.symm (z - ((0 : R3), centreHeight))‖) : viewWeight ρ z = 1 :=
  straightWeight_of_ge (q := ((0 : ℝ), _)) hρ (by
    show 3 * ρ ≤ 4 * ‖spaceTime.symm _‖
    linarith)

theorem abs_height_le (z : R3 × ℝ) :
    |z.2 - centreHeight| ≤ ‖spaceTime.symm (z - ((0 : R3), centreHeight))‖ :=
  le_trans (le_of_eq (by simp [spaceTime_symm_apply])) (PiLp.norm_apply_le _ 3)

theorem norm_side_le (z : R3 × ℝ) :
    ‖z.1‖ ≤ ‖spaceTime.symm (z - ((0 : R3), centreHeight))‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_three, spaceTime_symm_apply]
    simp
    nlinarith [sq_nonneg (z.2 - centreHeight)])

/-- At nonnegative heights the view is the scaled model. -/
theorem viewWeight_of_nonneg (hρ : 0 < ρ) (hρc : ρ ≤ -centreHeight) {z : R3 × ℝ} (hz : 0 ≤ z.2) :
    viewWeight ρ z = 1 :=
  viewWeight_of_ge hρ ((show ρ ≤ |z.2 - centreHeight| by
    linarith [le_abs_self (z.2 - centreHeight)]).trans (abs_height_le z))

theorem viewSide_pos (hr : 0 < r) (z : R3 × ℝ) : 0 < viewSide r ρ z := by
  obtain ⟨h0, h1⟩ := viewWeight_mem (ρ := ρ) z
  have hD := one_le_modelDenom z
  have ha : 0 < 1 / (2 * r) := by positivity
  have hb : 0 < 2 / (r * modelDenom z) := by positivity
  rw [viewSide, div_eq_mul_one_div]
  rcases h1.eq_or_lt with e | h1'
  · rw [e]; linarith
  · nlinarith [mul_pos (sub_pos.2 h1') ha, mul_nonneg h0 hb.le]

theorem contDiffAt_viewWeight (hρ : 0 < ρ) {z : R3 × ℝ} (hz : z ≠ ((0 : R3), centreHeight)) :
    ContDiffAt ℝ ∞ (viewWeight ρ) z := by
  have hne : spaceTime.symm (z - ((0 : R3), centreHeight)) ≠ 0 := fun e =>
    hz (sub_eq_zero.1 (spaceTime.symm.map_eq_zero_iff.1 e))
  exact Real.smoothTransition.contDiffAt.comp z
    (((contDiffAt_const.mul ((spaceTime.symm.contDiff.comp (contDiff_id.sub contDiff_const)
      ).contDiffAt.norm ℝ hne)).div contDiffAt_const hρ.ne').sub contDiffAt_const)

theorem contDiffAt_viewSide (hr : 0 < r) (hρ : 0 < ρ) {z : R3 × ℝ}
    (hz : z ≠ ((0 : R3), centreHeight)) : ContDiffAt ℝ ∞ (viewSide r ρ) z :=
  ((contDiffAt_const.sub (contDiffAt_viewWeight hρ hz)).div_const _).add
    ((contDiffAt_viewWeight hρ hz).mul (contDiffAt_const.div
      (contDiffAt_const.mul contDiff_modelDenom.contDiffAt)
      (mul_pos hr (zero_lt_one.trans_le (one_le_modelDenom z))).ne'))

theorem contDiffAt_viewDown (hρ : 0 < ρ) {z : R3 × ℝ} (hz : z ≠ ((0 : R3), centreHeight)) :
    ContDiffAt ℝ ∞ (viewDown r ρ) z :=
  ((contDiffAt_const.sub (contDiffAt_viewWeight hρ hz)).mul
    (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const))).add
    ((contDiffAt_viewWeight hρ hz).mul (contDiff_modelDown.contDiffAt.div_const _))

theorem contDiffAt_viewVec (hr : 0 < r) (hρ : 0 < ρ) {z : R3 × ℝ}
    (hz : z ≠ ((0 : R3), centreHeight)) : ContDiffAt ℝ ∞ (viewVec r ρ) z :=
  spaceTime.symm.contDiff.contDiffAt.comp z (((contDiffAt_viewSide hr hρ hz).smul
    (Knot.mirrorMap.contDiff.contDiffAt.comp z contDiffAt_fst)).prodMk
      (contDiffAt_viewDown hρ hz))

theorem norm_viewVec_sq (z : R3 × ℝ) :
    ‖viewVec r ρ z‖ ^ 2 = (viewSide r ρ z * ‖z.1‖) ^ 2 + viewDown r ρ z ^ 2 := by
  rw [viewVec, Knot.norm_sq_eq_sum_four, spaceTime_symm_apply, mul_pow,
    Knot.norm_sq_eq_sum_three, Knot.mirrorMap_apply]
  simp
  ring

/-- The point of space for the direction of the view. -/
def viewFactor (r ρ : ℝ) (z : R3 × ℝ) : ℝ :=
  viewSide r ρ z / (‖viewVec r ρ z‖ - viewDown r ρ z)

/-- The point of space for the direction of the view. -/
def viewSpot (r ρ : ℝ) (z : R3 × ℝ) : R3 := viewFactor r ρ z • z.1

theorem viewVec_ne_zero {z : R3 × ℝ} (h : viewDown r ρ z < 0) : viewVec r ρ z ≠ 0 := fun e => by
  have := norm_viewVec_sq (r := r) (ρ := ρ) z
  rw [e, norm_zero] at this
  nlinarith [sq_nonneg (viewSide r ρ z * ‖z.1‖)]

theorem viewFactor_pos (hr : 0 < r) {z : R3 × ℝ} (h : viewDown r ρ z < 0) :
    0 < viewFactor r ρ z :=
  div_pos (viewSide_pos hr z) (by linarith [norm_nonneg (viewVec r ρ z)])

theorem coe_skyPoint_apply (X : R3) : (skyPoint X : E4) =
    spaceTime.symm ((2 / (‖X‖ ^ 2 + 1)) • Knot.mirrorMap X, (‖X‖ ^ 2 - 1) / (‖X‖ ^ 2 + 1)) := by
  rw [skyPoint, Knot.stereoInv_coe, Knot.stereoVec, norm_mirrorMap, spaceTime_symm_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- **The direction of the view, as a point of space.** -/
theorem inv_norm_smul_viewVec {z : R3 × ℝ} (h : viewDown r ρ z < 0) :
    ‖viewVec r ρ z‖⁻¹ • viewVec r ρ z = (skyPoint (viewSpot r ρ z) : E4) := by
  have hsq := norm_viewVec_sq (r := r) (ρ := ρ) z
  have hn : 0 < ‖viewVec r ρ z‖ := norm_pos_iff.2 (viewVec_ne_zero h)
  rw [coe_skyPoint_apply, viewVec, ← map_smul, Prod.smul_mk, smul_smul, smul_eq_mul, viewSpot,
    map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul]
  rw [← viewVec]
  unfold viewFactor
  set n := ‖viewVec r ρ z‖
  set β := viewSide r ρ z
  set γ := viewDown r ρ z
  have hd : 0 < n - γ := by linarith
  have hX : (β / (n - γ)) ^ 2 * ‖z.1‖ ^ 2 = (n + γ) / (n - γ) := by
    field_simp
    linarith
  rw [hX]
  congr 1
  refine Prod.ext (congrArg (· • Knot.mirrorMap z.1) ?_) ?_
  · field_simp
    ring_nf
    field_simp
  · field_simp
    ring_nf
    field_simp

/-- A direction of the view that is a point of space near `0` goes down, and it is that point. -/
theorem viewDown_neg_of_eq {z : R3 × ℝ} (hz : viewVec r ρ z ≠ 0) {X : R3} (hX : ‖X‖ < 1)
    (e : ‖viewVec r ρ z‖⁻¹ • viewVec r ρ z = (skyPoint X : E4)) :
    viewDown r ρ z < 0 ∧ viewSpot r ρ z = X := by
  have hn : 0 < ‖viewVec r ρ z‖ := norm_pos_iff.2 hz
  have h3 : (‖viewVec r ρ z‖⁻¹ * viewDown r ρ z) = (‖X‖ ^ 2 - 1) / (‖X‖ ^ 2 + 1) := by
    rw [coe_skyPoint_apply, viewVec, ← map_smul] at e
    have := congrArg Prod.snd (spaceTime.symm.injective e)
    simpa [viewVec] using this
  have hneg : (‖X‖ ^ 2 - 1) / (‖X‖ ^ 2 + 1) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [norm_nonneg X]) (by positivity)
  have hd : viewDown r ρ z < 0 := by
    by_contra hc
    nlinarith [mul_nonneg (inv_pos.2 hn).le (not_lt.1 hc)]
  exact ⟨hd, skyPoint_injective (Subtype.ext ((inv_norm_smul_viewVec hd).symm.trans e))⟩

/-! ### The cones over the place -/

theorem pressTime_le_neg_one {t : ℝ} (ht : t ≤ centreHeight) : pressTime t ≤ -1 := by
  rw [← pressTime_centreHeight]
  exact strictMonoOn_pressTime.monotoneOn (ht.trans_lt centreHeight_neg) centreHeight_neg ht

theorem neg_one_lt_pressTime {t : ℝ} (ht : centreHeight < t) : -1 < pressTime t := by
  rcases lt_or_ge t 0 with h | h
  · rw [← pressTime_centreHeight]
    exact strictMonoOn_pressTime centreHeight_neg h ht
  · rw [pressTime_of_nonneg h]; norm_num

/-- Where the view goes down, it is over the place, the point is near the axis and the model is
in a fixed range. -/
theorem of_viewDown_neg (hr : 0 < r) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {z : R3 × ℝ}
    (h : viewDown r ρ z < 0) :
    centreHeight < z.2 ∧ ‖z.1‖ < 1 ∧ 2 / (5 * r) ≤ viewSide r ρ z ∧ viewSide r ρ z ≤ 2 / r := by
  obtain ⟨h0, h1⟩ := viewWeight_mem (ρ := ρ) z
  have hτ := pressTime_nonpos z.2
  have hD := one_le_modelDenom z
  have hk : 0 < centreRate / (2 * r) := div_pos centreRate_pos (by positivity)
  have ht : centreHeight < z.2 := by
    by_contra hc
    have hτ1 := pressTime_le_neg_one (not_lt.1 hc)
    have hm : 0 ≤ modelDown z :=
      div_nonneg (by nlinarith [sq_nonneg ‖z.1‖]) (by linarith)
    have : 0 ≤ viewDown r ρ z := add_nonneg
      (mul_nonneg (sub_nonneg.2 h1) (by nlinarith [not_lt.1 hc]))
      (mul_nonneg h0 (div_nonneg hm hr.le))
    linarith
  have hτ1 := neg_one_lt_pressTime ht
  have hx : ‖z.1‖ < 1 := by
    rcases lt_or_ge ‖spaceTime.symm (z - ((0 : R3), centreHeight))‖ ρ with hv | hv
    · exact ((norm_side_le z).trans_lt hv).trans_le hρ1
    · rw [viewDown, viewWeight_of_ge hρ hv, sub_self, zero_mul, zero_add, one_mul,
        div_lt_iff₀ hr, zero_mul, modelDown, div_lt_iff₀ (by linarith), zero_mul] at h
      nlinarith [sq_nonneg (pressTime z.2), norm_nonneg z.1]
  have hD5 : modelDenom z ≤ 5 := by
    unfold modelDenom
    nlinarith [norm_nonneg z.1, mul_nonneg (neg_nonneg.2 hτ)
      (show 0 ≤ pressTime z.2 + 1 by linarith)]
  have e1 : 2 / (5 * r) ≤ 1 / (2 * r) ∧ 1 / (2 * r) ≤ 2 / r := by
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith
  have e2 : 2 / (5 * r) ≤ 2 / (r * modelDenom z) ∧ 2 / (r * modelDenom z) ≤ 2 / r := by
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
      nlinarith [mul_le_mul_of_nonneg_left hD5 hr.le, mul_le_mul_of_nonneg_left hD hr.le]
  refine ⟨ht, hx, ?_, ?_⟩ <;> rw [viewSide, div_eq_mul_one_div (1 - _)]
  · nlinarith [mul_le_mul_of_nonneg_left e1.1 (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left e2.1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left e1.2 (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left e2.2 h0]

/-- The pressed time rises from `-1` linearly, both ways. -/
theorem exists_pressTime_bounds : ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ t, centreHeight < t →
    l * min (t - centreHeight) 1 ≤ pressTime t + 1 ∧
      pressTime t + 1 ≤ C * min (t - centreHeight) 1 := by
  set c := centreHeight
  have hc : Continuous (dslope pressTime c) := continuous_iff_continuousAt.2 fun t => by
    by_cases h : t = c
    · subst h
      exact continuousAt_dslope_same.2 (contDiff_pressTime.differentiable (by simp) _)
    · exact (continuousAt_dslope_of_ne h).2 contDiff_pressTime.continuous.continuousAt
  have hsl : ∀ t, c < t → dslope pressTime c t * (t - c) = pressTime t + 1 := fun t ht => by
    rw [dslope_of_ne _ ht.ne', slope_def_field, div_mul_cancel₀ _ (sub_pos.2 ht).ne',
      pressTime_centreHeight, sub_neg_eq_add]
  have hpos : ∀ t, c ≤ t → 0 < dslope pressTime c t := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [dslope_same]
      exact centreRate_pos
    · have := hsl t ht
      have h1 : 0 < pressTime t + 1 := by linarith [neg_one_lt_pressTime ht]
      exact pos_of_mul_pos_left (this ▸ h1) (sub_pos.2 ht).le
  have hne : (Icc c (max 0 (c + 1))).Nonempty :=
    nonempty_Icc.2 ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨b, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨min (dslope pressTime c a) 1, max (dslope pressTime c b) 1,
    lt_min (hpos a ha.1) one_pos, lt_max_of_lt_right one_pos, fun t ht => ?_⟩
  rcases le_total t (max 0 (c + 1)) with h | h
  · have hmem : t ∈ Icc c (max 0 (c + 1)) := ⟨ht.le, h⟩
    have e := hsl t ht
    have h1 : min (dslope pressTime c a) 1 * (t - c) ≤ pressTime t + 1 := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hmin hmem)) (sub_pos.2 ht).le
    have h2 : pressTime t + 1 ≤ max (dslope pressTime c b) 1 * (t - c) := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right ((hmax hmem).trans (le_max_left _ _)) (sub_pos.2 ht).le
    refine ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _)
      (le_min (hpos a ha.1).le zero_le_one)).trans h1, ?_⟩
    rcases le_total (t - c) 1 with h3 | h3
    · rwa [min_eq_left h3]
    · rw [min_eq_right h3, mul_one]
      linarith [le_max_right (dslope pressTime c b) 1, pressTime_nonpos t]
  · have h0 : 0 ≤ t := le_trans (le_max_left _ _) h
    have h1 : 1 ≤ t - c := by linarith [(le_max_right 0 (c + 1)).trans h]
    rw [pressTime_of_nonneg h0, min_eq_right h1, mul_one, mul_one, zero_add]
    exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- **The cones over the place**: narrow ones go down, their directions stand for points bounded
below against the points, and only their points stand for points near `0`. -/
theorem exists_axialBounds (hr : 0 < r) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ e a C : ℝ, 0 < e ∧ 0 < a ∧ 0 < C ∧
      (∀ z : R3 × ℝ, centreHeight < z.2 → ‖z.1‖ < e * min (z.2 - centreHeight) 1 →
        viewDown r ρ z < 0 ∧ a ≤ viewFactor r ρ z * min (z.2 - centreHeight) 1) ∧
      ∀ z : R3 × ℝ, viewDown r ρ z < 0 → ‖viewSpot r ρ z‖ ≤ 1 / 2 →
        ‖z.1‖ ≤ C * ‖viewSpot r ρ z‖ * min (z.2 - centreHeight) 1 := by
  obtain ⟨l, C₁, hl, hC₁, hτb⟩ := exists_pressTime_bounds
  set C₀ := centreRate / (2 * r) + 2 * C₁ / r
  have hC₀ : 0 < C₀ := add_pos (div_pos centreRate_pos (by positivity)) (by positivity)
  -- the depth of the view
  have hdepth : ∀ z : R3 × ℝ, viewDown r ρ z < 0 →
      -viewDown r ρ z ≤ C₀ * min (z.2 - centreHeight) 1 := fun z hz => by
    obtain ⟨ht, -, -, -⟩ := of_viewDown_neg hr hρ hρ1 hz
    obtain ⟨h0, h1⟩ := viewWeight_mem (ρ := ρ) z
    set m := min (z.2 - centreHeight) 1
    have hm : 0 < m := lt_min (sub_pos.2 ht) one_pos
    have hlin : (1 - viewWeight ρ z) * (centreRate / (2 * r) * (z.2 - centreHeight)) ≤
        centreRate / (2 * r) * m := by
      rcases h1.eq_or_lt with e | hlt
      · rw [e, sub_self, zero_mul]
        exact mul_nonneg (div_nonneg centreRate_pos.le (by positivity)) hm.le
      · have hv : z.2 - centreHeight ≤ 1 := by
          by_contra hc
          refine hlt.ne (viewWeight_of_ge hρ ?_)
          exact (hρ1.trans (not_le.1 hc).le).trans ((le_abs_self _).trans (abs_height_le z))
        rw [show m = z.2 - centreHeight from min_eq_left hv]
        exact mul_le_of_le_one_left (mul_nonneg (div_nonneg centreRate_pos.le (by positivity))
          (sub_pos.2 ht).le) (by linarith)
    have hmod : viewWeight ρ z * (-modelDown z / r) ≤ 2 * C₁ / r * m := by
      have hτ := hτb z.2 ht
      have hτ0 := pressTime_nonpos z.2
      have hτ1 := neg_one_lt_pressTime ht
      have hD := one_le_modelDenom z
      have h : -modelDown z ≤ 2 * C₁ * m := by
        rw [modelDown, ← neg_div, div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ‖z.1‖, mul_nonneg (mul_nonneg hC₁.le hm.le) (sub_nonneg.2 hD), hτ.2]
      calc viewWeight ρ z * (-modelDown z / r) ≤ viewWeight ρ z * (2 * C₁ * m / r) := by gcongr
        _ ≤ 2 * C₁ * m / r := mul_le_of_le_one_left (by positivity) h1
        _ = 2 * C₁ / r * m := by ring
    calc -viewDown r ρ z = (1 - viewWeight ρ z) * (centreRate / (2 * r) * (z.2 - centreHeight)) +
          viewWeight ρ z * (-modelDown z / r) := by rw [viewDown]; ring
      _ ≤ C₀ * m := by rw [add_mul]; exact add_le_add hlin hmod
  refine ⟨min 1 (l / 2), 2 / (5 * r) / (2 / r + 2 * C₀), 15 * r * C₀, lt_min one_pos (half_pos hl),
    by positivity, by positivity, fun z ht hx => ?_, fun z hz hX => ?_⟩
  · set m := min (z.2 - centreHeight) 1
    have hm : 0 < m := lt_min (sub_pos.2 ht) one_pos
    have hm1 : m ≤ 1 := min_le_right _ _
    have hxm : ‖z.1‖ ≤ m := hx.le.trans (mul_le_of_le_one_left hm.le (min_le_left _ _))
    obtain ⟨h0, h1⟩ := viewWeight_mem (ρ := ρ) z
    have hτ0 := pressTime_nonpos z.2
    have hτ1 := neg_one_lt_pressTime ht
    have hx2 : ‖z.1‖ ≤ l / 2 * m :=
      hx.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le)
    have hneg : modelDown z < 0 := by
      refine div_neg_of_neg_of_pos ?_ (zero_lt_one.trans_le (one_le_modelDenom z))
      nlinarith [(hτb z.2 ht).1, norm_nonneg z.1,
        mul_le_mul hxm hx2 (norm_nonneg _) hm.le,
        mul_le_mul_of_nonneg_left hm1 (mul_pos hl hm).le]
    have hlin : -(centreRate / (2 * r)) * (z.2 - centreHeight) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos centreRate_pos (by positivity)))
        (sub_pos.2 ht)
    have hd : viewDown r ρ z < 0 := by
      rw [viewDown]
      rcases h1.eq_or_lt with e | hlt
      · rw [e, sub_self, zero_mul, zero_add, one_mul]
        exact div_neg_of_neg_of_pos hneg hr
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.2 hlt) hlin)
          (mul_nonpos_of_nonneg_of_nonpos h0 (div_nonpos_of_nonpos_of_nonneg hneg.le hr.le))
    obtain ⟨-, -, hb1, hb2⟩ := of_viewDown_neg hr hρ hρ1 hd
    refine ⟨hd, ?_⟩
    set β := viewSide r ρ z
    set γ := viewDown r ρ z
    set n := ‖viewVec r ρ z‖
    have hden : n - γ ≤ (2 / r + 2 * C₀) * m := by
      have hn : n ≤ β * ‖z.1‖ + -γ := by
        refine (sq_le_sq₀ (norm_nonneg _) ?_).1 ?_
        · exact add_nonneg (mul_nonneg (viewSide_pos hr z).le (norm_nonneg _)) (by linarith)
        · rw [norm_viewVec_sq]
          nlinarith [mul_nonneg (mul_nonneg (viewSide_pos (ρ := ρ) hr z).le (norm_nonneg z.1))
            (neg_pos.2 hd).le]
      nlinarith [hdepth z hd, mul_le_mul hb2 hxm (norm_nonneg _) (by positivity)]
    show _ ≤ β / (n - γ) * m
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [norm_nonneg (viewVec r ρ z)])]
    calc 2 / (5 * r) / (2 / r + 2 * C₀) * (n - γ)
        ≤ 2 / (5 * r) / (2 / r + 2 * C₀) * ((2 / r + 2 * C₀) * m) := by gcongr
      _ = 2 / (5 * r) * m := by field_simp
      _ ≤ β * m := mul_le_mul_of_nonneg_right hb1 hm.le
  · obtain ⟨ht, -, hb1, -⟩ := of_viewDown_neg hr hρ hρ1 hz
    set X := viewSpot r ρ z with hXdef
    set β := viewSide r ρ z
    set γ := viewDown r ρ z
    set n := ‖viewVec r ρ z‖
    have hd : 0 < n - γ := by linarith [norm_nonneg (viewVec r ρ z)]
    have hnX : ‖X‖ * (n - γ) = β * ‖z.1‖ := by
      rw [hXdef, viewSpot, norm_smul, Real.norm_of_nonneg (viewFactor_pos hr hz).le, viewFactor,
        mul_right_comm]
      show β / (n - γ) * (n - γ) * ‖z.1‖ = _
      rw [div_mul_cancel₀ _ hd.ne']
    have hn : n ^ 2 = (β * ‖z.1‖) ^ 2 + γ ^ 2 := norm_viewVec_sq z
    -- the vertical part is at least three fifths
    have hv : n - γ ≤ 3 * -γ := by
      have h4 : ‖X‖ ^ 2 * (n - γ) ≤ 1 / 4 * (n - γ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg X]) hd.le
      have h5 : ‖X‖ ^ 2 * (n - γ) = n + γ := by
        apply mul_left_cancel₀ hd.ne'
        linear_combination (‖X‖ * (n - γ) + β * ‖z.1‖) * hnX - hn
      linarith
    calc ‖z.1‖ ≤ 5 * r / 2 * (β * ‖z.1‖) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (norm_nonneg _) (by
            rw [div_le_iff₀ (by positivity)] at hb1
            linarith)
      _ ≤ 5 * r / 2 * (‖X‖ * (3 * (C₀ * min (z.2 - centreHeight) 1))) := by
          rw [← hnX]
          gcongr
          linarith [hdepth z hz]
      _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hr.le hC₀.le) (norm_nonneg X))
            (le_min (sub_pos.2 ht).le zero_le_one)]

end Lasagna.GlTwo

end

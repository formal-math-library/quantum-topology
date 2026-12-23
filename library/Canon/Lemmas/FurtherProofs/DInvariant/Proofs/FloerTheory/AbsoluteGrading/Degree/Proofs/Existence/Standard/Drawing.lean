import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.HoledPlane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Dual
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Stems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LineLayout

/-!
# The drawing of the standard layout

The coordinate draws the surface cut along the standard circles, less infinity, onto the plane less
the discs.  Across the rim of a left disc it extends by the coordinate of the annulus, across that
of a right disc by the glued coordinate.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.sideRead q`: the extension from a side.
* `FloerTheory.AbsoluteGrading.LineModel.lineLayout n`: the layout.
-/

noncomputable section

open Set Metric Filter Function FloerAnalysis HeegaardFloer

open scoped Topology Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {n : ℕ} {i : Fin n} {v : ℂ}

open Classical in
/-- The extension of the coordinate from a side. -/
def sideRead (q : Fin (n * 2)) : Point n → ℂ :=
  if (finProdFinEquiv.symm q).2 = 0 then chart (.rim (finProdFinEquiv.symm q).1)
  else glue n (finProdFinEquiv.symm q).1 ∘ chart (.rim (finProdFinEquiv.symm q).1)

/-- Where it is used. -/
def sideSource (q : Fin (n * 2)) : Set (Point n) :=
  (chart (.rim (finProdFinEquiv.symm q).1)).source

/-- From a left side it is the coordinate of the annulus. -/
theorem sideRead_sideA (i : Fin n) :
    sideRead (sideA i) = chart (.rim i) ∧ sideSource (sideA i) = (chart (.rim i)).source := by
  simp [sideRead, sideSource, sideA]

/-- From a right side it is glued. -/
theorem sideRead_sideB (i : Fin n) : sideRead (sideB i) = glue n i ∘ chart (.rim i) ∧
    sideSource (sideB i) = (chart (.rim i)).source := by
  simp [sideRead, sideSource, sideB]

/-- Gluing keeps the orientation. -/
theorem det_mfderiv_glue_pos (h : v + mid n i ≠ 0) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (glue n i) v : ℂ →L[ℝ] ℂ).det := by
  rw [mfderiv_eq_fderiv, ((hasDerivAt_glue h).hasFDerivAt.restrictScalars ℝ).fderiv]
  refine det_restrictScalars_pos _ ?_
  simpa using h

/-- The coordinate of a point of a chart across a rim, with its point. -/
theorem exists_eq_of_mem_source {x : Point n} (hx : x ∈ (chart (.rim i)).source) :
    ∃ v ∈ collar n i, x = rimPoint i v ∧ chart (.rim i) x = v := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨v, hv, rfl, chart_param (k := .rim i) hv⟩

/-- A point of an annulus lies on the circle exactly when it is on the rim. -/
theorem rimPoint_mem_range_circleAt (hv : v ∈ collar n i) :
    rimPoint i v ∈ range (circleAt i) ↔ ‖v + mid n i‖ = 1 := by
  rcases le_or_gt 1 ‖v + mid n i‖ with h | h
  · rw [rimPoint_of_le h, point_mem_range_circleAt (isPlanePoint_of_collar hv h)]
  · rw [rimPoint_of_lt h,
      point_mem_range_circleAt (isPlanePoint_of_mem_openPlane (glue_mem_openPlane hv h))]
    exact iff_of_false (glue_mem_openPlane hv h i).1.ne' h.ne

/-- The circle in the chart across it. -/
theorem chart_circleAt (i : Fin n) (t : Circle) :
    circleAt i t ∈ (chart (.rim i)).source ∧
      chart (.rim i) (circleAt i t) = -(mid n i : ℂ) + conj (t : ℂ) := by
  rw [circleAt_eq]
  exact ⟨param_mem_source (k := .rim i) (mem_collar_of_eq_one (norm_circleAt i t)),
    chart_param (k := .rim i) (mem_collar_of_eq_one (norm_circleAt i t))⟩

/-- The conjugate of a round loop turns minus once, its opposite once. -/
theorem loopTurns_conj_and_neg :
    loopTurns (fun t : Circle => conj (t : ℂ)) = -1 ∧
      loopTurns (fun t : Circle => -(t : ℂ)) = 1 := by
  have h1 : loopTurns (fun t : Circle => (t : ℂ)) = 1 := by
    simpa using loopTurns_round one_pos
  constructor
  · have h := loopTurns_zpow (f := fun t : Circle => (t : ℂ)) (by fun_prop)
      (fun t => Circle.coe_ne_zero t) (-1)
    rw [h1] at h
    refine Eq.trans (congrArg loopTurns (funext fun t => ?_)) (h.trans (by norm_num))
    rw [zpow_neg_one, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  · have h := loopTurns_mul (f := fun _ : Circle => (-1 : ℂ)) (f' := fun t : Circle => (t : ℂ))
      continuous_const (fun _ => by norm_num) (by fun_prop) fun t => Circle.coe_ne_zero t
    rw [loopTurns_const (by norm_num), h1, zero_add] at h
    refine Eq.trans (congrArg loopTurns (funext fun t => ?_)) h
    simp

/-- The far part of the coordinate tends to infinity at infinity. -/
theorem tendsto_norm_coord :
    Tendsto (fun x : Point n => ‖coord x‖) (𝓝[≠] infinity) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  set c := min (4 * (n : ℝ) + 3)⁻¹ (|b| + 1)⁻¹
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hsrc : infPoint '' ball 0 c ∈ 𝓝 (infinity : Point n) :=
    ((chart .puncture).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_ball (min_le_left _ _) : ball 0 c ⊆ infDom n)).mem_nhds
        ⟨0, mem_ball_self hc, infPoint_zero⟩
  filter_upwards [nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with x ⟨u, hu, hux⟩ hx
  have hu0 : u ≠ 0 := fun h => hx (by rw [← hux, h, infPoint_zero]; rfl)
  have hdom : u ∈ infDom n := ball_subset_ball (min_le_left _ _) hu
  rw [← hux, infPoint_of_ne hu0, coord_point (isPlanePoint_of_mem_openPlane
    (inv_mem_openPlane hdom hu0)), norm_inv]
  have h := (mem_ball_zero_iff.1 hu).trans_le (min_le_right _ _)
  rw [lt_inv_comm₀ (norm_pos_iff.2 hu0) (by positivity)] at h
  linarith [le_abs_self b]

/-- The coordinate is smooth on the cut surface. -/
theorem contMDiffOn_coord :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ coord (cutDomain (infinity (n := n)) circleAt) := by
  rw [cutDomain_eq]
  rintro _ ⟨w, hw, rfl⟩
  refine (contMDiffAt_of_param (k := .plane) hw ?_).contMDiffWithinAt
  exact contDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
    (isOpen_openPlane.mem_nhds hw) fun u hu => coord_point (isPlanePoint_of_mem_openPlane hu))

variable (n) in
/-- **The standard layout.** -/
def lineLayout : LineLayout (infinity : Point n) (farDisc n) circleAt dualAt stemAt fun _ => 0 where
  draw := coord
  centre := centre n
  radius _ := 1
  radius_pos _ := one_pos
  separated := separated_centre
  far := 4 * (n : ℝ) + 4
  lt_far := forall_side
    (fun i => by
      rw [centre_sideA, norm_neg, Complex.norm_real, Real.norm_of_nonneg
        (by linarith [four_le_mid i])]
      linarith [mid_le i])
    (fun i => by
      rw [centre_sideB, Complex.norm_real, Real.norm_of_nonneg (by linarith [four_le_mid i])]
      linarith [mid_le i])
  smooth := contMDiffOn_coord.of_le (by simp)
  preserves := by
    rw [cutDomain_eq]
    rintro _ ⟨w, hw, rfl⟩
    have hs : point n w ∈ (chart .plane).source := param_mem_source (k := .plane) hw
    have he : coord =ᶠ[𝓝 (point n w)] chart .plane := by
      filter_upwards [(chart .plane).open_source.mem_nhds hs] with x hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact (coord_point (isPlanePoint_of_mem_openPlane hu)).trans
        (chart_param (k := .plane) hu).symm
    rw [he.mfderiv_eq]
    exact det_mfderiv_chart_pos hs
  injOn := by
    rw [cutDomain_eq]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [coord_point (isPlanePoint_of_mem_openPlane hv),
      coord_point (isPlanePoint_of_mem_openPlane hw)] at h
    rw [h]
  image_eq := by
    rw [cutDomain_eq, image_image, image_congr fun w hw =>
      coord_point (isPlanePoint_of_mem_openPlane hw), image_id', openPlane_eq]
  mem_of_far := by
    rw [cutDomain_eq]
    rintro _ ⟨w, hw, rfl⟩ h
    rw [coord_point (isPlanePoint_of_mem_openPlane hw)] at h
    exact point_mem_farDisc h
  far_of_zero _ _ h := absurd h one_ne_zero
  sideMap := sideRead
  sideSet := sideSource
  isOpen_sideSet q := (chart _).open_source
  range_subset i := by
    rw [(sideRead_sideA i).2, (sideRead_sideB i).2, inter_self]
    rintro _ ⟨t, rfl⟩
    exact (chart_circleAt i t).1
  sideMap_smooth := by
    have hc : ∀ i : Fin n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (chart (.rim i))
        (chart (.rim i)).source := fun i =>
      (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (n := ∞) (chart_mem _))).of_le (by simp)
    refine forall_side (fun i => ?_) fun i => ?_
    · rw [(sideRead_sideA i).1, (sideRead_sideA i).2]
      exact hc i
    · rw [(sideRead_sideB i).1, (sideRead_sideB i).2]
      intro x hx
      obtain ⟨v, hv, -, hxv⟩ := exists_eq_of_mem_source hx
      exact ((contDiffAt_glue (add_mid_ne_zero hv)).contMDiffAt.comp_of_eq
        ((hc i).contMDiffAt ((chart _).open_source.mem_nhds hx)) hxv).contMDiffWithinAt
  sideMap_preserves := by
    refine forall_side (fun i => ?_) fun i => ?_
    · rw [(sideRead_sideA i).1, (sideRead_sideA i).2]
      exact fun x hx => det_mfderiv_chart_pos hx
    · rw [(sideRead_sideB i).1, (sideRead_sideB i).2]
      intro x hx
      obtain ⟨v, hv, -, hxv⟩ := exists_eq_of_mem_source hx
      rw [det_mfderiv_comp (hxv ▸ ((hasDerivAt_glue (add_mid_ne_zero hv)).differentiableAt
        |>.restrictScalars ℝ).mdifferentiableAt) (mdifferentiableAt_atlas (chart_mem _) hx)]
      exact mul_pos (hxv ▸ det_mfderiv_glue_pos (add_mid_ne_zero hv)) (det_mfderiv_chart_pos hx)
  sideMap_injOn := by
    refine forall_side (fun i => ?_) fun i => ?_
    · rw [(sideRead_sideA i).1, (sideRead_sideA i).2]
      exact (chart _).injOn
    · rw [(sideRead_sideB i).1, (sideRead_sideB i).2]
      exact (LeftInverse.injective (g := unglue n i) (unglue_glue i)).comp_injOn (chart _).injOn
  sideA_rim i x hx := by
    rw [(sideRead_sideA i).2] at hx
    obtain ⟨v, hv, rfl, hxv⟩ := exists_eq_of_mem_source hx
    rw [(sideRead_sideA i).1, hxv, centre_sideA, sub_neg_eq_add, rimPoint_mem_range_circleAt hv]
  sideB_rim i x hx := by
    rw [(sideRead_sideB i).2] at hx
    obtain ⟨v, hv, rfl, hxv⟩ := exists_eq_of_mem_source hx
    rw [(sideRead_sideB i).1, comp_apply, hxv, centre_sideB, norm_glue_sub, inv_eq_one,
      rimPoint_mem_range_circleAt hv]
  sideMap_eq := by
    refine forall_side (fun i x hx h => ?_) fun i x hx h => ?_
    · rw [(sideRead_sideA i).2] at hx
      obtain ⟨v, hv, rfl, hxv⟩ := exists_eq_of_mem_source hx
      rw [(sideRead_sideA i).1, hxv, centre_sideA, sub_neg_eq_add] at h
      rw [(sideRead_sideA i).1, hxv, cutDomain_eq, rimPoint_of_le h.le,
        coord_point (isPlanePoint_of_collar hv h.le)]
      exact ⟨⟨v, mem_openPlane_of_collar hv h, rfl⟩, rfl⟩
    · rw [(sideRead_sideB i).2] at hx
      obtain ⟨v, hv, rfl, hxv⟩ := exists_eq_of_mem_source hx
      rw [(sideRead_sideB i).1, comp_apply, hxv, centre_sideB, norm_glue_sub] at h
      have h1 : ‖v + mid n i‖ < 1 :=
        (one_lt_inv₀ (norm_pos_iff.2 (add_mid_ne_zero hv))).1 h
      rw [(sideRead_sideB i).1, comp_apply, hxv, cutDomain_eq, rimPoint_of_lt h1,
        coord_point (isPlanePoint_of_mem_openPlane (glue_mem_openPlane hv h1))]
      exact ⟨⟨_, glue_mem_openPlane hv h1, rfl⟩, rfl⟩
  turns_sideA i := by
    refine Eq.trans (congrArg loopTurns (funext fun t => ?_)) loopTurns_conj_and_neg.1
    rw [(sideRead_sideA i).1, (chart_circleAt i t).2, centre_sideA]
    ring
  turns_sideB i := by
    refine Eq.trans (congrArg loopTurns (funext fun t => ?_)) loopTurns_conj_and_neg.2
    rw [(sideRead_sideB i).1, comp_apply, (chart_circleAt i t).2, centre_sideB, glue,
      sub_sub_cancel_left, add_right_comm, neg_add_cancel, zero_add, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, inv_inv]
  track := trackAt
  track_smooth := contMDiff_trackAt
  track_eq i t ht := (stemAt_eq ht).symm
  track_regular i t ht := by
    rw [pathVelocity_trackAt i ht.1.ne']
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (pow_ne_zero _ ht.1.ne')))
      Complex.I_ne_zero
  track_injOn i := (injOn_trackAt i).mono fun _ h => h.1
  track_mem i t ht := by
    rw [cutDomain_eq, trackAt_of_ne i ht.1.ne']
    exact ⟨_, stemLine_mem i (div_ne_zero (sub_ne_zero.2 ht.2.ne) ht.1.ne'), rfl⟩
  track_inward i u hu _ t ht := by
    rw [trackAt_of_ne i hu.1.ne', trackAt_of_ne i ht.1.ne', coord_point (isPlanePoint_stemLine i _),
      coord_point (isPlanePoint_stemLine i _), stemLine, stemLine, Complex.norm_add_mul_I,
      Complex.norm_add_mul_I]
    have h1 : (t - 1) / t < (u - 1) / u := by
      rw [div_lt_div_iff₀ ht.1 hu.1]
      linarith [ht.2]
    have h2 : (u - 1) / u < 0 := div_neg_of_neg_of_pos (by linarith [hu.2]) hu.1
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  track_far i := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [trackAt_of_ne i ht.ne', coord_point (isPlanePoint_stemLine i _)]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [stemLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    rw [show (t - 1) / t = 1 - t⁻¹ by field_simp]
    exact le_trans (by linarith) (neg_le_abs _)
  track_one := trackAt_one
  track_end i := ⟨-1, by norm_num, by
    rw [pathVelocity_trackAt i one_ne_zero, velocity_circleAt_zero]
    simp⟩
  track_side i := by
    have hmem : trackAt i 1 ∈ (chart (.rim i)).source := by
      rw [trackAt_one]
      exact (chart_circleAt i _).1
    filter_upwards [nhdsWithin_le_nhds ((contMDiff_trackAt i).continuous.continuousAt.preimage_mem_nhds
      ((chart (.rim i)).open_source.mem_nhds hmem)), Ioo_mem_nhdsLT one_pos] with t ht ht'
    refine ⟨(sideRead_sideA i).2.symm ▸ ht, ?_⟩
    obtain ⟨v, hv, hvx, hxv⟩ := exists_eq_of_mem_source ht
    have hs : (t - 1) / t ≠ 0 := div_ne_zero (sub_ne_zero.2 ht'.2.ne) ht'.1.ne'
    rw [trackAt_of_ne i ht'.1.ne'] at hvx
    have hve : v = stemLine i ((t - 1) / t) := by
      obtain ⟨-, -, hcase⟩ := coord_rimPoint hv
      rw [← hvx, coord_point (isPlanePoint_stemLine i _)] at hcase
      rcases hcase with ⟨-, h, -⟩ | ⟨hd, -⟩
      · exact h.symm
      · have h1 := (Complex.abs_re_le_norm (stemLine i ((t - 1) / t) - mid n i)).trans_lt hd
        simp [stemLine, abs_lt] at h1
        linarith [four_le_mid i]
    rw [(sideRead_sideA i).1, hxv, hve, centre_sideA, sub_neg_eq_add]
    exact (one_le_norm_stemLine i _).2 hs
  circle_attaching := isAttachingFamily_circleAt
  dual_attaching := isAttachingFamily_dualAt
  isDualPair := isDualPair_circleAt_dualAt
  intersection_eq_one := algebraicIntersection_circleAt_dualAt
  centre_im := forall_side (fun i => by simp [centre_sideA]) fun i => by simp [centre_sideB]
  centre_sideA_lt i j h := by
    simp only [centre_sideA, Complex.neg_re, Complex.ofReal_re]
    linarith [mid_gap h]
  centre_sideB_lt i j h := by
    simp only [centre_sideB, Complex.ofReal_re]
    linarith [mid_gap h]
  centre_sideA_lt_sideB i j := by
    simp only [centre_sideA, centre_sideB, Complex.neg_re, Complex.ofReal_re]
    linarith [four_le_mid i, four_le_mid j]
  draw_smooth := contMDiffOn_coord
  tendsto_draw := tendsto_norm_coord
  dual_upper i x hx hcut := by
    rw [cutDomain_eq] at hcut
    obtain ⟨w, hw, rfl⟩ := hcut
    rw [coord_point (isPlanePoint_of_mem_openPlane hw)]
    exact ((point_mem_range_dualAt (isPlanePoint_of_mem_openPlane hw)).1 hx).2
  dual_side_upper i x hx := by
    obtain ⟨⟨t, rfl⟩, s, hs⟩ := hx
    obtain ⟨-, -, hc⟩ := eq_crossing hs.symm
    rw [hc, crossing, ← rimPoint_of_le (norm_arc_zero i).ge, (sideRead_sideA i).1,
      (sideRead_sideB i).1, comp_apply, show chart (.rim i) (rimPoint i _) = _ from
        chart_param (k := .rim i) (mem_collar_of_eq_one (norm_arc_zero i)), glue_arc_arcParam]
    exact ⟨arc_im_pos (arcParam_pos i _), arc_im_pos (arcParam_pos i _)⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

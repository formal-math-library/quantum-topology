import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Surface
import Mathlib.Algebra.Order.Star.Real

/-!
# The surface of the standard layout is closed

The surface is Hausdorff, compact and connected: the distance from infinity and the logarithmic
distances from the rims separate points that share no chart, finitely many compact pieces cover it,
and vertical rays join every plane point to infinity.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.isPreconnected_ray`: the rays.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.det_mfderiv_chart_pos`: the charts
  keep the orientation. -/

noncomputable section

open Set Metric Filter FloerAnalysis

open scoped Topology Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open FurtherProofs.DInvariant

variable {n : ℕ} {i j : Fin n} {v w : ℂ}

open Classical in
/-- The distance from infinity. -/
def farness (p : Point n) : ℝ :=
  if p = infinity then 0 else (max ‖coord p‖ (4 * (n : ℝ) + 2))⁻¹

open Classical in
/-- The logarithmic distance from the rim of the circle `i`, capped. -/
def rimness (i : Fin n) (p : Point n) : ℝ :=
  if p = infinity then Real.log 2
  else min (Real.log 2) (min |Real.log ‖coord p + mid n i‖| |Real.log ‖coord p - mid n i‖|)

/-- The distance from infinity of a plane point. -/
theorem farness_point (h : IsPlanePoint n w) :
    farness (point n w) = (max ‖w‖ (4 * (n : ℝ) + 2))⁻¹ := by
  rw [farness, if_neg (point_ne_infinity h), coord_point h]

/-- The distance from a rim of a plane point. -/
theorem rimness_point (h : IsPlanePoint n w) : rimness i (point n w) =
    min (Real.log 2) (min |Real.log ‖w + mid n i‖| |Real.log ‖w - mid n i‖|) := by
  rw [rimness, if_neg (point_ne_infinity h), coord_point h]

/-- Two away from a centre the distance is capped. -/
theorem log_two_le_abs_log {x : ℝ} (h : 2 ≤ x) : Real.log 2 ≤ |Real.log x| :=
  (Real.log_le_log two_pos h).trans (le_abs_self _)

/-- Two away from both centres of a circle the distance from its rim is capped. -/
theorem rimness_eq_log_two (h : IsPlanePoint n w) (ha : 2 ≤ ‖w + mid n i‖)
    (hb : 2 ≤ ‖w - mid n i‖) : rimness i (point n w) = Real.log 2 := by
  rw [rimness_point h]
  exact min_eq_left (le_min (log_two_le_abs_log ha) (log_two_le_abs_log hb))

/-- The distance from infinity is continuous. -/
theorem continuous_farness : Continuous (farness (n := n)) := by
  refine continuous_iff.2 fun k => ?_
  match k with
  | .puncture =>
    refine continuous_norm.continuousOn.congr fun u (hu : u ∈ infDom n) => ?_
    rcases eq_or_ne u 0 with rfl | h0
    · simp [param, infPoint_zero, farness]
    · show farness (infPoint u) = ‖u‖
      rw [infPoint_of_ne h0, farness_point (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu h0)),
        max_eq_left (by linarith [lt_norm_inv hu h0]), norm_inv, inv_inv]
  | .plane =>
    have hc : Continuous fun w : ℂ => (max ‖w‖ (4 * (n : ℝ) + 2))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun w => by positivity
    exact hc.continuousOn.congr fun w hw => farness_point (isPlanePoint_of_mem_openPlane hw)
  | .rim i =>
    refine (continuousOn_const (c := (4 * (n : ℝ) + 2)⁻¹)).congr fun v hv => ?_
    obtain ⟨hp, he, -⟩ := coord_rimPoint hv
    show farness (rimPoint i v) = _
    rw [he, farness_point hp, max_eq_right (norm_coord_rimPoint_le hv)]

/-- In its annulus the distance from a rim is read from the radius. -/
theorem rimness_rimPoint (hv : v ∈ collar n i) :
    rimness i (rimPoint i v) = min (Real.log 2) |Real.log ‖v + mid n i‖| := by
  obtain ⟨hp, he, hcase⟩ := coord_rimPoint hv
  rw [he, rimness_point hp]
  rcases hcase with ⟨hd, hc, -⟩ | ⟨hd, hc, -⟩
  · have hb := log_two_le_abs_log ((two_lt_of_add hd).2 i).le
    rw [hc] at hb ⊢
    rw [min_comm |Real.log ‖v + _‖|, ← min_assoc, min_eq_left hb]
  · have hb := log_two_le_abs_log ((two_lt_of_sub hd).2 i).le
    rw [hc] at hb ⊢
    rw [← min_assoc, min_eq_left hb, norm_glue_sub, Real.log_inv, abs_neg]

/-- The distances from the rims are continuous. -/
theorem continuous_rimness (i : Fin n) : Continuous (rimness i) := by
  refine continuous_iff.2 fun k => ?_
  match k with
  | .puncture =>
    refine (continuousOn_const (c := Real.log 2)).congr fun u (hu : u ∈ infDom n) => ?_
    rcases eq_or_ne u 0 with rfl | h0
    · simp [param, infPoint_zero, rimness]
    · show rimness i (infPoint u) = _
      have hm : ‖(mid n i : ℂ)‖ ≤ 4 * n := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [four_le_mid i])]
        exact mid_le i
      rw [infPoint_of_ne h0]
      refine rimness_eq_log_two (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu h0)) ?_ ?_
      · have := norm_sub_le (u⁻¹ + mid n i) (mid n i : ℂ)
        rw [add_sub_cancel_right] at this
        linarith [lt_norm_inv hu h0]
      · have := norm_add_le (u⁻¹ - mid n i) (mid n i : ℂ)
        rw [sub_add_cancel] at this
        linarith [lt_norm_inv hu h0]
  | .plane =>
    refine ContinuousOn.congr ?_ fun w hw =>
      rimness_point (isPlanePoint_of_mem_openPlane hw)
    have h1 : ContinuousOn (fun w : ℂ => |Real.log ‖w + mid n i‖|) (openPlane n) :=
      (ContinuousOn.log (by fun_prop) fun w hw => (zero_lt_one.trans (hw i).1).ne').abs
    have h2 : ContinuousOn (fun w : ℂ => |Real.log ‖w - mid n i‖|) (openPlane n) :=
      (ContinuousOn.log (by fun_prop) fun w hw => (zero_lt_one.trans (hw i).2).ne').abs
    exact continuous_min.comp_continuousOn
      (continuousOn_const.prodMk (continuous_min.comp_continuousOn (h1.prodMk h2)))
  | .rim j =>
    by_cases hij : j = i
    · subst hij
      refine ContinuousOn.congr ?_ fun v hv => rimness_rimPoint hv
      exact continuous_min.comp_continuousOn (continuousOn_const.prodMk
        (ContinuousOn.log (by fun_prop) fun v hv => norm_ne_zero_iff.2 (add_mid_ne_zero hv)).abs)
    · refine (continuousOn_const (c := Real.log 2)).congr fun v hv => ?_
      obtain ⟨hp, he, hcase⟩ := coord_rimPoint hv
      show rimness i (rimPoint j v) = _
      rw [he]
      rcases hcase with ⟨hd, -⟩ | ⟨hd, -⟩
      · exact rimness_eq_log_two hp ((two_lt_of_add hd).1 i (Ne.symm hij)).le
          ((two_lt_of_add hd).2 i).le
      · exact rimness_eq_log_two hp ((two_lt_of_sub hd).2 i).le
          ((two_lt_of_sub hd).1 i (Ne.symm hij)).le

instance : T2Space (Point n) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases hf : farness p = farness q
  swap
  · exact separated_by_continuous continuous_farness hf
  by_cases hr : ∀ i, rimness i p = rimness i q
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hr
    exact separated_by_continuous (continuous_rimness i) hi
  -- otherwise the two points share a chart
  suffices ∃ k, p ∈ (chart k).source ∧ q ∈ (chart k).source by
    obtain ⟨k, hp, hq⟩ := this
    obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ :=
      t2_separation fun e => hpq ((chart k).injOn hp hq e)
    exact ⟨_, _, (chart k).isOpen_inter_preimage hu, (chart k).isOpen_inter_preimage hv,
      ⟨hp, hpu⟩, ⟨hq, hqv⟩, disjoint_left.2 fun x h h' => disjoint_left.1 huv h.2 h'.2⟩
  have hpos : ∀ w, IsPlanePoint n w → 0 < farness (point n w) := fun w hw => by
    rw [farness_point hw]
    positivity
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩ <;> rcases exists_eq q with rfl | ⟨v, hv, rfl⟩
  · exact absurd rfl hpq
  · exact absurd hf (by rw [farness, if_pos rfl]; exact (hpos v hv).ne)
  · exact absurd hf (by nth_rw 2 [farness]; rw [if_pos rfl]; exact (hpos w hw).ne')
  have hzero : ∀ {x : ℂ} {i : Fin n}, IsPlanePoint n x →
      (rimness i (point n x) = 0 ↔ ‖x + mid n i‖ = 1) := fun {x i} hx => by
    rw [rimness_point hx]
    constructor
    · intro h
      by_contra hne
      have h1 : 0 < |Real.log ‖x + mid n i‖| := abs_pos.2
        (Real.log_ne_zero_of_pos_of_ne_one (zero_lt_one.trans_le (hx i).1) hne)
      have h2 : 0 < |Real.log ‖x - mid n i‖| := abs_pos.2 (Real.log_pos (hx i).2).ne'
      exact (lt_min (Real.log_pos one_lt_two) (lt_min h1 h2)).ne' h
    · intro h
      simp [h, (Real.log_pos one_lt_two).le]
  rcases rim_or_open hw with ⟨i, hi⟩ | ho
  · refine ⟨.rim i, ?_, ?_⟩
    · exact ⟨w, mem_collar_of_eq_one hi, rimPoint_of_le hi.ge⟩
    · have hv1 : ‖v + mid n i‖ = 1 := (hzero hv).1 ((hr i).symm.trans ((hzero hw).2 hi))
      exact ⟨v, mem_collar_of_eq_one hv1, rimPoint_of_le hv1.ge⟩
  · refine ⟨.plane, ⟨w, ho, rfl⟩, v, ?_, rfl⟩
    refine (rim_or_open hv).resolve_left ?_
    rintro ⟨i, hi⟩
    exact (ho i).1.ne' ((hzero hw).1 ((hr i).trans ((hzero hv).2 hi)))

instance : RiemannSurface (Point n) where
  toT2Space := inferInstance

/-- The plane points depend continuously on their coordinates. -/
theorem continuousOn_point : ContinuousOn (point n) {w | IsPlanePoint n w} := fun w hw => by
  rcases rim_or_open hw with ⟨i, hi⟩ | ho
  · have hc := mem_collar_of_eq_one hi
    refine (((continuousOn_param (.rim i)).continuousAt
      ((isOpen_dom _).mem_nhds hc)).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (rimPoint_of_le (hu i).1).symm
    · exact (rimPoint_of_le hi.ge).symm
  · exact ((continuousOn_param .plane).continuousAt
      ((isOpen_dom _).mem_nhds ho)).continuousWithinAt

/-- The closed disc about infinity beyond the far radius. -/
def farDisc (n : ℕ) : Set (Point n) := infPoint '' closedBall 0 (4 * (n : ℝ) + 4)⁻¹

/-- It lies in the chart about infinity. -/
theorem closedBall_subset_infDom : closedBall 0 (4 * (n : ℝ) + 4)⁻¹ ⊆ infDom n :=
  closedBall_subset_ball (inv_strictAnti₀ (by positivity) (by linarith))

/-- It is compact. -/
theorem isCompact_farDisc : IsCompact (farDisc n) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_param .puncture).mono closedBall_subset_infDom)

/-- It contains infinity. -/
theorem infinity_mem_farDisc : infinity ∈ farDisc n :=
  ⟨0, mem_closedBall_self (by positivity), infPoint_zero⟩

/-- The far points are in it. -/
theorem point_mem_farDisc (h : 4 * (n : ℝ) + 4 ≤ ‖w‖) : point n w ∈ farDisc n := by
  have h0 : w ≠ 0 := fun e => by
    rw [e, norm_zero] at h
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨w⁻¹, ?_, by rw [infPoint_of_ne (inv_ne_zero h0), inv_inv]⟩
  rw [mem_closedBall_zero_iff, norm_inv]
  exact inv_anti₀ (by positivity) h

instance : CompactSpace (Point n) := by
  refine isCompact_univ_iff.1 ?_
  set K : Set ℂ := closedBall 0 (4 * (n : ℝ) + 4) ∩
    ⋂ i : Fin n, {w : ℂ | 3 / 2 ≤ ‖w + mid n i‖ ∧ 3 / 2 ≤ ‖w - mid n i‖}
  set R : Fin n → Set ℂ := fun i => closedBall (-(mid n i : ℂ)) (3 / 2) ∩
    {v : ℂ | 2 / 3 ≤ ‖v + mid n i‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_iInter fun i => by
    rw [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))
  have hKsub : K ⊆ openPlane n := fun w hw i => by
    have := mem_iInter.1 hw.2 i
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hR : ∀ i, IsCompact (R i) := fun i =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hRsub : ∀ i, R i ⊆ collar n i := fun i v hv => by
    obtain ⟨h1, h2 : 2 / 3 ≤ ‖v + mid n i‖⟩ := hv
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at h1
    exact ⟨by linarith, by linarith⟩
  have hcov : (univ : Set (Point n)) =
      farDisc n ∪ (point n '' K ∪ ⋃ i, rimPoint i '' R i) := by
    refine (eq_univ_of_forall fun p => ?_).symm
    rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
    · exact Or.inl infinity_mem_farDisc
    rcases le_or_gt (4 * (n : ℝ) + 4) ‖w‖ with hfar | hnear
    · exact Or.inl (point_mem_farDisc hfar)
    refine Or.inr ?_
    by_cases hK' : ∀ i : Fin n, 3 / 2 ≤ ‖w + mid n i‖ ∧ 3 / 2 ≤ ‖w - mid n i‖
    · exact Or.inl ⟨w, ⟨mem_closedBall_zero_iff.2 hnear.le, mem_iInter.2 hK'⟩, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.1 hK'
    refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
    rcases not_and_or.1 hi with ha | hb
    · refine ⟨w, ⟨?_, ?_⟩, rimPoint_of_le (hw i).1⟩
      · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        linarith
      · show (2 : ℝ) / 3 ≤ _
        linarith [(hw i).1]
    · have h1 : ‖unglue n i w + mid n i‖ < 1 := by
        rw [norm_unglue_add]
        exact inv_lt_one_of_one_lt₀ (hw i).2
      refine ⟨unglue n i w, ⟨?_, ?_⟩, by rw [rimPoint_of_lt h1, glue_unglue]⟩
      · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        linarith
      · show (2 : ℝ) / 3 ≤ _
        rw [norm_unglue_add, show (2 : ℝ) / 3 = (3 / 2)⁻¹ by norm_num]
        exact inv_anti₀ (by linarith [(hw i).2]) (not_le.1 hb).le
  rw [hcov]
  exact isCompact_farDisc.union ((hK.image_of_continuousOn
    ((continuousOn_param .plane).mono hKsub)).union (isCompact_iUnion fun i =>
      (hR i).image_of_continuousOn ((continuousOn_param (.rim i)).mono (hRsub i))))

/-- Along a vertical ray away from the line the distances from real points do not decrease. -/
theorem norm_add_le_ray (c : ℝ) {s : ℝ} (hs : 0 ≤ w.im * s) :
    ‖w + c‖ ≤ ‖w + s * Complex.I + c‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp [Complex.normSq_apply]
  nlinarith

/-- The vertical ray from a plane point away from the line stays among plane points. -/
theorem isPlanePoint_ray (h : IsPlanePoint n w) {s : ℝ} (hs : 0 ≤ w.im * s) :
    IsPlanePoint n (w + s * Complex.I) := fun i => by
  refine ⟨(h i).1.trans (norm_add_le_ray _ hs), (h i).2.trans_le ?_⟩
  simpa [sub_eq_add_neg] using norm_add_le_ray (-mid n i) hs

/-- A vertical ray from a plane point joins it to infinity. -/
theorem isPreconnected_ray (h : IsPlanePoint n w) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : 0 ≤ ε * w.im) : IsPreconnected
      (insert infinity ((fun s : ℝ => point n (w + (ε * s : ℝ) * Complex.I)) '' Ici 0)) := by
  set f : ℝ → Point n := fun s => point n (w + (ε * s : ℝ) * Complex.I) with hf
  have hsub : ∀ s ∈ Ici (0 : ℝ), IsPlanePoint n (w + (ε * s : ℝ) * Complex.I) := fun s hs =>
    isPlanePoint_ray h (by nlinarith [mem_Ici.1 hs])
  have hc : ContinuousOn f (Ici 0) :=
    continuousOn_point.comp (by fun_prop) hsub
  refine (isPreconnected_Ici.image f hc).subset_closure (subset_insert _ _) ?_
  refine insert_subset ?_ subset_closure
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((continuousOn_param .puncture).continuousAt
    (isOpen_ball.mem_nhds (show (0 : ℂ) ∈ infDom n from mem_ball_self (by positivity)))
    (show t ∈ 𝓝 (param .puncture 0) by simpa [param, infPoint_zero] using ht))
  set s : ℝ := ‖w‖ + r⁻¹ + 1 with hsdef
  have hs : 0 ≤ s := by positivity
  have hbig : r⁻¹ < ‖w + (ε * s : ℝ) * Complex.I‖ := by
    have h1 : ‖((ε * s : ℝ) : ℂ) * Complex.I‖ = s := by
      rcases hε with rfl | rfl <;> simp [abs_of_nonneg hs]
    have h2 := norm_sub_le (w + (ε * s : ℝ) * Complex.I) w
    rw [add_sub_cancel_left, h1, hsdef] at h2
    linarith
  refine ⟨f s, ?_, s, hs, rfl⟩
  have h0 : w + (ε * s : ℝ) * Complex.I ≠ 0 :=
    norm_pos_iff.1 ((inv_pos.2 hr).trans hbig)
  have hm : (w + (ε * s : ℝ) * Complex.I)⁻¹ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_comm₀ hr (norm_pos_iff.2 h0)).1 hbig
  have hin := hball hm
  rw [mem_preimage, param, infPoint_of_ne (inv_ne_zero h0), inv_inv] at hin
  exact hin

instance : ConnectedSpace (Point n) where
  toNonempty := inferInstance
  isPreconnected_univ := by
    refine isPreconnected_of_forall infinity fun p _ => ?_
    rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
    · exact ⟨{infinity}, subset_univ _, rfl, rfl, isPreconnected_singleton⟩
    obtain ⟨ε, hε, hεw⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * w.im := by
      rcases le_total 0 w.im with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    refine ⟨_, subset_univ _, mem_insert _ _, ?_, isPreconnected_ray hw hε hεw⟩
    exact mem_insert_of_mem _ ⟨0, self_mem_Ici, by simp⟩

/-- A map to the plane is continuously differentiable at a point where it is so in a
parametrisation. -/
theorem contMDiffAt_of_param {k : Patch n} {z : ℂ} (hz : z ∈ dom k) {f : Point n → ℂ}
    {m : WithTop ℕ∞} [IsManifold 𝓘(ℝ, ℂ) m (Point n)] (h : ContDiffAt ℝ m (f ∘ param k) z) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m f (param k z) := by
  have hs := param_mem_source hz
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m (chart k) (param k z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem k)) hs
  refine ((h.contMDiffAt.comp_of_eq hc (chart_param hz))).congr_of_eventuallyEq ?_
  filter_upwards [(chart k).open_source.mem_nhds hs] with q hq
  exact congrArg f (param_chart hq).symm

/-- Every chart is the preferred one at some point. -/
theorem exists_chart_eq (k : Patch n) : ∃ p : Point n, chartAt ℂ p = chart k := by
  match k with
  | .puncture => exact ⟨infinity, by rw [chartAt_eq, patchAt_infinity]⟩
  | .plane =>
    refine ⟨point n ((4 * (n : ℝ) + 2 : ℝ) : ℂ), ?_⟩
    rw [chartAt_eq, patchAt_open (mem_openPlane_of_far ?_)]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  | .rim i =>
    refine ⟨point n (-(mid n i : ℂ) + 1), ?_⟩
    rw [chartAt_eq, patchAt_rim (i := i) (by simp)]

/-- The charts keep the orientation. -/
theorem det_mfderiv_chart_pos {k : Patch n} {q : Point n} (hq : q ∈ (chart k).source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chart k) q : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨p, hp⟩ := exists_chart_eq k
  rw [← hp] at hq ⊢
  exact det_mfderiv_chartAt_pos hq

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

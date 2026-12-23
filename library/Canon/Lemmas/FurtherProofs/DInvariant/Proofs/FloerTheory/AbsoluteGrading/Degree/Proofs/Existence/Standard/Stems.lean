import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ArrivalSide
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Separation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Curves
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The stems of the standard layout

The stem `i` comes from infinity straight up along the vertical line through the rightmost point of
the left disc `i`, which touches the disc there.  All leave infinity in one direction and arrive
tangentially from the left of their circles.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.trackAt i`: the vertical line, regular through infinity.
* `FloerTheory.AbsoluteGrading.LineModel.stemAt i`: the stem.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.isTangentTo_stemAt_infinity`,
  `isTangentTo_stemAt_end`: the directions at the ends.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.arrivesSide_stemAt`: the side of
  the arrival. -/

noncomputable section

open Set Metric Filter Function FloerAnalysis HeegaardFloer

open scoped Topology Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {n : ℕ} {i : Fin n} {s t : ℝ}

/-- The line of a stem at the height `s`. -/
def stemLine (i : Fin n) (s : ℝ) : ℂ := ((-mid n i + 1 : ℝ) : ℂ) + s * Complex.I

/-- Its height from the centre. -/
theorem stemLine_add (i : Fin n) (s : ℝ) : stemLine i s + mid n i = 1 + s * Complex.I := by
  simp only [stemLine]
  push_cast
  ring

/-- It touches the disc at height zero. -/
theorem norm_stemLine_zero (i : Fin n) : ‖stemLine i 0 + mid n i‖ = 1 := by
  simp [stemLine_add]

/-- Otherwise it is outside it. -/
theorem one_le_norm_stemLine (i : Fin n) (s : ℝ) :
    1 ≤ ‖stemLine i s + mid n i‖ ∧ (s ≠ 0 → 1 < ‖stemLine i s + mid n i‖) := by
  rw [stemLine_add, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, Complex.norm_add_mul_I]
  refine ⟨Real.one_le_sqrt.2 (by nlinarith), fun hs => ?_⟩
  rw [Real.lt_sqrt (by norm_num)]
  have : 0 < s ^ 2 := by positivity
  nlinarith

/-- Off height zero it is in the open plane. -/
theorem stemLine_mem (i : Fin n) (hs : s ≠ 0) : stemLine i s ∈ openPlane n := fun j => by
  have hre : ∀ c : ℝ, (stemLine i s + c).re = -mid n i + 1 + c := fun c => by simp [stemLine]
  have h4 := four_le_mid i
  have h4' := four_le_mid j
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · exact (one_le_norm_stemLine j s).2 hs
    · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [hre]
      rcases le_abs.1 (four_le_abs_sub hj) with h | h
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith))
  · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    rw [sub_eq_add_neg, ← Complex.ofReal_neg, hre]
    exact lt_abs.2 (Or.inr (by linarith))

/-- It consists of plane points. -/
theorem isPlanePoint_stemLine (i : Fin n) (s : ℝ) : IsPlanePoint n (stemLine i s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact isPlanePoint_of_collar (mem_collar_of_eq_one (norm_stemLine_zero i))
      (norm_stemLine_zero i).ge
  · exact isPlanePoint_of_mem_openPlane (stemLine_mem i hs)

/-- **The vertical line through the rightmost point**, at infinity at the time zero. -/
def trackAt (i : Fin n) (t : ℝ) : Point n :=
  if t = 0 then infinity else point n (stemLine i ((t - 1) / t))

/-- The inverse coordinate of the line. -/
def trackInv (i : Fin n) (t : ℝ) : ℂ := t / (t * (-mid n i + 1 : ℝ) + (t - 1 : ℝ) * Complex.I)

/-- Its denominator does not vanish. -/
theorem trackInv_den_ne_zero (i : Fin n) (t : ℝ) :
    (t * (-mid n i + 1 : ℝ) + (t - 1 : ℝ) * Complex.I : ℂ) ≠ 0 := fun e => by
  have h1 := congrArg Complex.im e
  have h2 := congrArg Complex.re e
  simp [sub_eq_zero] at h1 h2
  subst h1
  rcases h2 with h | h
  · norm_num at h
  · linarith [four_le_mid i]

/-- The line in the inverse coordinate. -/
theorem trackAt_eq_infPoint (i : Fin n) (t : ℝ) : trackAt i t = infPoint (trackInv i t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [trackAt, trackInv, infPoint_zero]
  · have h0 : trackInv i t ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.2 ht) (trackInv_den_ne_zero i t)
    rw [trackAt, if_neg ht, infPoint_of_ne h0]
    refine congrArg (point n) ?_
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    rw [trackInv, inv_div, stemLine]
    push_cast
    field_simp

/-- The line off infinity. -/
theorem trackAt_of_ne (i : Fin n) (ht : t ≠ 0) :
    trackAt i t = point n (stemLine i ((t - 1) / t)) := if_neg ht

/-- The inverse coordinate is smooth. -/
theorem contDiff_trackInv (i : Fin n) {m : ℕ∞} : ContDiff ℝ m (trackInv i) := by
  unfold trackInv
  simp only [div_eq_mul_inv]
  refine Complex.ofRealCLM.contDiff.mul (ContDiff.inv ?_ (trackInv_den_ne_zero i))
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)

/-- Its derivative at infinity. -/
theorem hasDerivAt_trackInv (i : Fin n) : HasDerivAt (trackInv i) Complex.I 0 := by
  have hden : HasDerivAt (fun t : ℝ => (t : ℂ) * (-mid n i + 1 : ℝ) + (t - 1 : ℝ) * Complex.I)
      ((-mid n i + 1 : ℝ) + Complex.I) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const _).add
      ((((hasDerivAt_id (0 : ℝ)).sub_const 1).ofReal_comp).mul_const Complex.I) |>.congr_deriv
        (by simp)
  refine ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).div hden
    (trackInv_den_ne_zero i 0)).congr_deriv ?_
  simp

/-- The height along the line. -/
theorem hasDerivAt_height (i : Fin n) (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ => stemLine i ((u - 1) / u)) ((((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) t := by
  have h := (((hasDerivAt_id t).sub_const 1).div (hasDerivAt_id t) ht).ofReal_comp.mul_const
    Complex.I |>.const_add (((-mid n i + 1 : ℝ) : ℂ))
  simpa [stemLine, sub_sub_cancel] using h

/-- **The line in the parametrisation of each of its points.** -/
theorem exists_read_track (i : Fin n) (t : ℝ) :
    ∃ (k : Patch n) (f : ℝ → ℂ), (∀ᶠ u in 𝓝 t, trackAt i u = param k (f u)) ∧ f t ∈ dom k ∧
      patchAt (trackAt i t) = k ∧ ContDiffAt ℝ 1 f t ∧
      (t = 0 → k = .puncture) ∧
      (t ≠ 0 → HasDerivAt f ((((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨.puncture, trackInv i, .of_forall fun u => trackAt_eq_infPoint i u, ?_, ?_,
      (contDiff_trackInv i).contDiffAt, fun _ => rfl, fun h => absurd rfl h⟩
    · rw [show trackInv i 0 = 0 by simp [trackInv]]
      exact mem_ball_self (by positivity)
    · rw [trackAt, if_pos rfl, patchAt_infinity]
  have hc : ContDiffAt ℝ 1 (fun u : ℝ => stemLine i ((u - 1) / u)) t := by
    unfold stemLine
    exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp t
      ((contDiffAt_id.sub contDiffAt_const).div contDiffAt_id ht)).mul contDiffAt_const)
  have hne : ∀ᶠ u in 𝓝 t, trackAt i u = point n (stemLine i ((u - 1) / u)) :=
    eventually_of_mem (isOpen_ne.mem_nhds ht) fun u hu => trackAt_of_ne i hu
  rcases eq_or_ne t 1 with rfl | h1
  · have e : stemLine i ((1 - 1) / 1) = stemLine i 0 := by norm_num
    refine ⟨.rim i, fun u => stemLine i ((u - 1) / u), hne.mono fun u hu => ?_, ?_, ?_, hc,
      fun h => absurd h ht, fun _ => hasDerivAt_height i ht⟩
    · exact hu.trans (rimPoint_of_le (one_le_norm_stemLine i _).1).symm
    · show stemLine i _ ∈ collar n i
      rw [e]
      exact mem_collar_of_eq_one (norm_stemLine_zero i)
    · rw [trackAt_of_ne i ht, e, patchAt_rim (norm_stemLine_zero i)]
  · have hs : (t - 1) / t ≠ 0 := div_ne_zero (sub_ne_zero.2 h1) ht
    exact ⟨.plane, fun u => stemLine i ((u - 1) / u), hne, stemLine_mem i hs,
      by rw [trackAt_of_ne i ht, patchAt_open (stemLine_mem i hs)], hc,
      fun h => absurd h ht, fun _ => hasDerivAt_height i ht⟩

/-- The line is continuously differentiable. -/
theorem contMDiff_trackAt (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (trackAt i) := fun t => by
  obtain ⟨k, f, hev, hf, -, hd, -⟩ := exists_read_track i t
  exact contMDiffAt_curve hev hf hd

/-- Its velocity. -/
theorem pathVelocity_trackAt (i : Fin n) (ht : t ≠ 0) :
    pathVelocity (trackAt i) t = (((t ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I := by
  obtain ⟨k, f, hev, hf, hk, -, -, hd⟩ := exists_read_track i t
  exact pathVelocity_eq hev hf hk (hd ht)

/-- The stem ends at the point of its circle at the angle zero. -/
theorem trackAt_one (i : Fin n) : trackAt i 1 = circleAt i (Circle.exp 0) := by
  simp [trackAt, circleAt, stemLine]

/-- It returns to no point on its way. -/
theorem injOn_trackAt (i : Fin n) : InjOn (trackAt i) (Ioi 0) := fun a ha b hb e => by
  rw [trackAt_of_ne i (ne_of_gt ha), trackAt_of_ne i (ne_of_gt hb)] at e
  have h : (a - 1) / a = (b - 1) / b := by
    simpa [stemLine] using congrArg Complex.im
      (point_injective (isPlanePoint_stemLine i _) (isPlanePoint_stemLine i _) e)
  have ha' : a ≠ 0 := ne_of_gt ha
  have hb' : b ≠ 0 := ne_of_gt hb
  field_simp at h
  linarith

/-- **The stem.** -/
def stemAt (i : Fin n) (t : ℝ) : Point n := trackAt i (max 0 (min 1 t))

/-- It is the line between its ends. -/
theorem stemAt_eq (h : t ∈ Icc (0 : ℝ) 1) : stemAt i t = trackAt i t := by
  rw [stemAt, min_eq_right h.2, max_eq_right h.1]

/-- The stem is continuous. -/
theorem continuous_stemAt (i : Fin n) : Continuous (stemAt i) :=
  (contMDiff_trackAt i).continuous.comp (by fun_prop)

/-- Before its start it stands at infinity. -/
theorem stemAt_of_nonpos (h : t ≤ 0) : stemAt i t = infinity := by
  rw [stemAt, max_eq_left ((min_le_right _ _).trans h), trackAt, if_pos rfl]

/-- After its end it stands at the end. -/
theorem stemAt_of_one_le (h : 1 ≤ t) : stemAt i t = circleAt i (Circle.exp 0) := by
  rw [stemAt, min_eq_left h, max_eq_right zero_le_one, trackAt_one]

/-- It does not return to infinity. -/
theorem stemAt_ne_infinity (h : 0 < t) : stemAt i t ≠ infinity := by
  have h' : max 0 (min 1 t) ≠ 0 := ne_of_gt (lt_max_of_lt_right (lt_min one_pos h))
  rw [stemAt, trackAt_of_ne i h']
  exact point_ne_infinity (isPlanePoint_stemLine i _)

/-- Before its end it is off the standard circles. -/
theorem stemAt_notMem (h : t < 1) : stemAt i t ∉ ⋃ j, range (circleAt j) := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [stemAt_of_nonpos h0, mem_iUnion]
    exact fun ⟨j, hj⟩ => infinity_notMem_range_circleAt hj
  · rw [stemAt_eq ⟨h0.le, h.le⟩, trackAt_of_ne i h0.ne', mem_iUnion]
    rintro ⟨j, hj⟩
    have hs : (t - 1) / t ≠ 0 := div_ne_zero (sub_ne_zero.2 h.ne) h0.ne'
    exact (stemLine_mem i hs j).1.ne' ((point_mem_range_circleAt
      (isPlanePoint_stemLine i _)).1 hj)

/-- The points of the stem. -/
theorem exists_of_mem_range_stemAt {p : Point n} (h : p ∈ range (stemAt i)) :
    ∃ t ∈ Icc (0 : ℝ) 1, p = trackAt i t := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩

/-- **The stem is thin.** -/
theorem interior_range_stemAt (i : Fin n) : interior (range (stemAt i)) = ∅ := by
  set O := interior (range (stemAt i))
  have hO : IsOpen O := isOpen_interior
  have hplane : ∀ w ∈ openPlane n, point n w ∉ O := fun w hw hwO => by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_openPlane.mem_nhds hw)
      (((continuousOn_param .plane).continuousAt
        (isOpen_openPlane.mem_nhds hw)).preimage_mem_nhds (hO.mem_nhds hwO)))
    have hre : ∀ v ∈ ball w ε, v.re = -mid n i + 1 := fun v hv => by
      obtain ⟨t, -, e⟩ := exists_of_mem_range_stemAt (interior_subset (hball hv).2)
      have hp := isPlanePoint_of_mem_openPlane (hball hv).1
      rcases eq_or_ne t 0 with rfl | ht
      · rw [trackAt, if_pos rfl] at e
        exact absurd e (point_ne_infinity hp)
      · rw [trackAt_of_ne i ht] at e
        rw [point_injective hp (isPlanePoint_stemLine i _) e]
        simp [stemLine]
    have h1 := hre w (mem_ball_self hε)
    have h2 := hre (w + (ε / 2 : ℝ)) (by simp [abs_of_pos hε]; linarith)
    simp at h2
    linarith
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (isOpen_ball.mem_nhds (show (0 : ℂ) ∈ infDom n from mem_ball_self (by positivity)))
      (((continuousOn_param .puncture).continuousAt (isOpen_ball.mem_nhds
        (show (0 : ℂ) ∈ infDom n from mem_ball_self (by positivity)))).preimage_mem_nhds
        (hO.mem_nhds (show param .puncture 0 ∈ O by rwa [param, infPoint_zero]))))
    have hu : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    obtain ⟨h1, h2⟩ := hball (show ((ε / 2 : ℝ) : ℂ) ∈ ball 0 ε by
      simp [abs_of_pos hε]; linarith)
    exact hplane _ (inv_mem_openPlane h1 hu) (by rwa [mem_preimage, param, infPoint_of_ne hu] at h2)
  rcases rim_or_open hw with ⟨j, hj⟩ | ho
  · have hc := mem_collar_of_eq_one hj
    have hcont : ContinuousAt (fun r : ℝ => -(mid n j : ℂ) + r * (w + mid n j)) 1 := by fun_prop
    have hmem : collar n j ∩ param (.rim j) ⁻¹' O ∈ 𝓝 w :=
      inter_mem ((isOpen_collar j).mem_nhds hc)
        (((continuousOn_param (.rim j)).continuousAt
          ((isOpen_collar j).mem_nhds hc)).preimage_mem_nhds
          (hO.mem_nhds (show param (.rim j) w ∈ O by rwa [param, rimPoint_of_le hj.ge])))
    have h1e : -(mid n j : ℂ) + (1 : ℝ) * (w + mid n j) = w := by push_cast; ring
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.preimage_mem_nhds (show collar n j ∩ param (.rim j) ⁻¹' O ∈
        𝓝 (-(mid n j : ℂ) + (1 : ℝ) * (w + mid n j)) by rwa [h1e]))
    obtain ⟨h1, h2⟩ := hball (show 1 + ε / 2 ∈ ball (1 : ℝ) ε by simp [abs_of_pos hε]; linarith)
    have hn : 1 < ‖-(mid n j : ℂ) + ((1 + ε / 2 : ℝ) : ℂ) * (w + mid n j) + mid n j‖ := by
      rw [add_right_comm, neg_add_cancel, zero_add, norm_mul, hj, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    exact hplane _ (mem_openPlane_of_collar h1 hn) (by rwa [mem_preimage, param, rimPoint_of_le hn.le] at h2)
  · exact hplane w ho hp

/-- **The stems leave infinity in one direction.** -/
theorem isTangentTo_stemAt_infinity (i : Fin n) :
    IsTangentTo (range (stemAt i)) infinity Complex.I := by
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 (hasDerivAt_trackInv i).isLittleO hη)
  set M : ℝ := |(-mid n i + 1)| + 1
  have hM : 0 < M := by positivity
  set c := min (δ / M) (4 * (n : ℝ) + 3)⁻¹
  have hc : 0 < c := lt_min (div_pos hδ hM) (by positivity)
  have hsrc : infPoint '' ball 0 c ∈ 𝓝 (infinity : Point n) :=
    ((chart .puncture).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_ball (min_le_right _ _) : ball 0 c ⊆ infDom n)).mem_nhds
        ⟨0, mem_ball_self hc, infPoint_zero⟩
  filter_upwards [nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with a ⟨u, hu, hua⟩ ha
  obtain ⟨t, ht, hta⟩ := exists_of_mem_range_stemAt ha
  have hdom : u ∈ infDom n := ball_subset_ball (min_le_right _ _) hu
  have hu' : ‖u‖ < δ / M := (mem_ball_zero_iff.1 hu).trans_le (min_le_left _ _)
  have hden : ‖(t : ℂ) * (-mid n i + 1 : ℝ) + (t - 1 : ℝ) * Complex.I‖ ≤ M := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have heq : trackInv i t = u := by
    have h := hua.trans (hta.trans (trackAt_eq_infPoint i t))
    by_cases ht0 : t = 0
    · subst ht0
      rw [show trackInv i 0 = 0 by simp [trackInv]] at h ⊢
      exact (injOn_param .puncture hdom (mem_ball_self (by positivity)) h).symm
    · have hne : trackInv i t ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.2 ht0) (trackInv_den_ne_zero i t)
      have hpl := isPlanePoint_stemLine i ((t - 1) / t)
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [infPoint_zero] at hua
        rw [trackAt_of_ne i ht0, ← hua] at hta
        exact absurd hta.symm (point_ne_infinity hpl)
      · have e1 := congrArg coord (hua.trans hta)
        rw [infPoint_of_ne hu0, coord_point (isPlanePoint_of_mem_openPlane
          (inv_mem_openPlane hdom hu0)), trackAt_of_ne i ht0, coord_point hpl] at e1
        have e2 := congrArg coord ((trackAt_of_ne i ht0).symm.trans (trackAt_eq_infPoint i t))
        rw [coord_point hpl, infPoint_of_ne hne] at e2
        have hpl' : IsPlanePoint n (trackInv i t)⁻¹ := by
          by_contra hno
          simp [point, hno, coord, infinity] at e2
          have := congrArg Complex.re e2
          simp [stemLine] at this
          linarith [four_le_mid i]
        rw [coord_point hpl'] at e2
        exact inv_injective (e2.symm.trans e1.symm)
  refine ⟨t, ?_⟩
  rw [chartAt_eq, patchAt_infinity, show chart .puncture a = u from hua ▸ chart_param hdom,
    show chart .puncture (infinity : Point n) = 0 from
      (congrArg _ infPoint_zero.symm).trans (chart_param (mem_ball_self (by positivity)))]
  have hts : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have hnorm : t = ‖u‖ * ‖(t : ℂ) * (-mid n i + 1 : ℝ) + (t - 1 : ℝ) * Complex.I‖ := by
      rw [← heq, trackInv, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (trackInv_den_ne_zero i t)),
        Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t = _ := hnorm
      _ ≤ ‖u‖ * M := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ < δ / M * M := mul_lt_mul_of_pos_right hu' hM
      _ = δ := div_mul_cancel₀ _ hM.ne'
  rw [← heq]
  simpa [trackInv, Real.norm_eq_abs] using hδ' hts

/-- **The stems reach their ends along the circles.** -/
theorem isTangentTo_stemAt_end (i : Fin n) :
    IsTangentTo (range (stemAt i)) (circleAt i (Circle.exp 0))
      (velocity (circleAt i) (Circle.exp 0)) := by
  intro η hη
  have hzero : circleAt i (Circle.exp 0) = rimPoint i (stemLine i 0) := by
    rw [← trackAt_one, trackAt_of_ne i one_ne_zero, rimPoint_of_le (norm_stemLine_zero i).ge]
    norm_num
  have hc := mem_collar_of_eq_one (norm_stemLine_zero i)
  have hsrc : circleAt i (Circle.exp 0) ∈ (chart (.rim i)).source :=
    hzero ▸ param_mem_source (k := .rim i) hc
  filter_upwards [nhdsWithin_le_nhds ((chart (.rim i)).open_source.mem_nhds hsrc),
    self_mem_nhdsWithin] with a has ha
  obtain ⟨t, -, rfl⟩ := exists_of_mem_range_stemAt ha
  obtain ⟨v, hv, hva⟩ := has
  replace hva : rimPoint i v = trackAt i t := hva
  have ht0 : t ≠ 0 := fun h => infPoint_ne_rimPoint (mem_ball_self (by positivity)) hv
    (infPoint_zero.trans (by rw [hva, trackAt, if_pos h]))
  set s := (t - 1) / t with hs
  have hv' : stemLine i s ∈ collar n i := by
    obtain ⟨-, he, hcase⟩ := coord_rimPoint hv
    rw [hva, trackAt_of_ne i ht0, coord_point (isPlanePoint_stemLine i _)] at hcase
    rcases hcase with ⟨hd, -⟩ | ⟨hd, -⟩
    · exact ⟨by linarith [(one_le_norm_stemLine i s).1], hd⟩
    · have h1 := (Complex.abs_re_le_norm (stemLine i s - mid n i)).trans_lt hd
      simp [stemLine, abs_lt] at h1
      linarith [four_le_mid i]
  refine ⟨-s, ?_⟩
  rw [chartAt_eq, hzero, rimPoint_of_le (norm_stemLine_zero i).ge,
    patchAt_rim (norm_stemLine_zero i), ← rimPoint_of_le (norm_stemLine_zero i).ge,
    trackAt_of_ne i ht0,
    ← rimPoint_of_le (one_le_norm_stemLine i s).1, show chart (.rim i) (rimPoint i (stemLine i s)) =
      stemLine i s from chart_param (k := .rim i) hv',
    show chart (.rim i) (rimPoint i (stemLine i 0)) = stemLine i 0 from chart_param (k := .rim i) hc,
    velocity_circleAt]
  have : stemLine i s - stemLine i 0 - (-s) • (-Complex.I * Complex.exp (-((0 : ℝ) : ℂ) * Complex.I)) = 0 := by
    simp [stemLine]
  rw [this, norm_zero]
  positivity

/-- The imaginary part in the straightened coordinate. -/
theorem im_straighten (u : ℂ) :
    (Complex.I * ((u - 1) / (u + 1))).im = (Complex.normSq u - 1) / Complex.normSq (u + 1) := by
  simp [Complex.div_re, Complex.normSq_apply]
  ring

/-- The velocity at the rightmost point of a circle. -/
theorem velocity_circleAt_zero (i : Fin n) :
    velocity (circleAt i) (Circle.exp 0) = -Complex.I := by
  rw [velocity_circleAt]
  simp

/-- **The stems arrive from the left.** -/
theorem arrivesSide_stemAt (i : Fin n) : ArrivesSide 1 (stemAt i) (circleAt i) 0 := by
  set f : ℂ → ℂ := fun v => Complex.I * ((v + mid n i - 1) / (v + mid n i + 1))
  set O : Set (Point n) := (chart (.rim i)).source ∩
    chart (.rim i) ⁻¹' {v : ℂ | v + mid n i + 1 ≠ 0} with hOdef
  have hfd : ∀ v : ℂ, v + mid n i + 1 ≠ 0 →
      HasDerivAt f (Complex.I * (2 / (v + mid n i + 1) ^ 2)) v := fun v hv => by
    refine ((((hasDerivAt_id v).add_const (mid n i : ℂ)).sub_const 1).div
      (((hasDerivAt_id v).add_const (mid n i : ℂ)).add_const 1) hv).const_mul Complex.I
        |>.congr_deriv ?_
    simp only [id_eq]
    ring
  have hat : ∀ φ : ℝ, chart (.rim i) (circleAt i (Circle.exp φ)) =
      -(mid n i : ℂ) + conj (Circle.exp φ : ℂ) := fun φ => by
    rw [circleAt_eq]
    exact chart_param (k := .rim i) (mem_collar_of_eq_one (norm_circleAt i _))
  have hmem : circleAt i (Circle.exp 0) ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [circleAt_eq]
      exact param_mem_source (k := .rim i) (mem_collar_of_eq_one (norm_circleAt i _))
    · rw [mem_preimage, mem_ofPred_eq, hat]
      simp
  refine ⟨O, f ∘ chart (.rim i), (chart (.rim i)).isOpen_inter_preimage (isOpen_ne_fun
    (by fun_prop) continuous_const), hmem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq e
    obtain ⟨hp1, hp2 : chart (.rim i) p + mid n i + 1 ≠ 0⟩ := hp
    obtain ⟨hq1, hq2 : chart (.rim i) q + mid n i + 1 ≠ 0⟩ := hq
    refine (chart (.rim i)).injOn hp1 hq1 ?_
    have h := mul_left_cancel₀ Complex.I_ne_zero e
    rw [div_eq_div_iff hp2 hq2] at h
    linear_combination h / 2
  · have : IsManifold 𝓘(ℝ, ℂ) 1 (Point n) := .of_le (n := ∞) (by simp)
    intro p hp
    obtain ⟨v, hv, rfl⟩ := hp.1
    have hv2 : v + mid n i + 1 ≠ 0 := by
      have := hp.2
      rwa [mem_preimage, mem_ofPred_eq, chart_param hv] at this
    refine (contMDiffAt_of_param (k := .rim i) hv ?_).contMDiffWithinAt
    have hf : ContDiffAt ℝ 1 f v := by
      simp only [f, div_eq_mul_inv]
      exact contDiffAt_const.mul (((contDiffAt_id.add contDiffAt_const).sub contDiffAt_const).mul
        (((contDiffAt_id.add contDiffAt_const).add contDiffAt_const).inv hv2))
    exact hf.congr_of_eventuallyEq (eventually_of_mem ((isOpen_dom _).mem_nhds hv) fun u hu =>
      congrArg f (chart_param hu))
  · intro p hp
    have hd := hfd _ hp.2
    have hchart := det_mfderiv_chart_pos (k := .rim i) hp.1
    rw [det_mfderiv_comp (hd.differentiableAt.restrictScalars ℝ).mdifferentiableAt
      (mdifferentiableAt_atlas (chart_mem _) hp.1)]
    refine mul_pos ?_ hchart
    rw [mfderiv_eq_fderiv, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    refine det_restrictScalars_pos _ ?_
    simpa using hp.2
  · refine .of_forall fun φ => ?_
    show (f (chart (.rim i) _)).im = 0
    rw [hat, im_straighten, show -(mid n i : ℂ) + conj (Circle.exp φ : ℂ) + mid n i =
      conj (Circle.exp φ : ℂ) by ring, Complex.normSq_conj, Circle.normSq_coe, sub_self, zero_div]
  · have hd : HasDerivAt (fun φ : ℝ => (f (chart (.rim i) (circleAt i (Circle.exp φ)))).re)
        (1 / 2) 0 := by
      have e : (fun φ : ℝ => (f (chart (.rim i) (circleAt i (Circle.exp φ)))).re) =
          fun φ : ℝ => (f (-(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I))).re :=
        funext fun φ => by rw [hat, conj_exp]
      have hcomp := (hfd _ (show -(mid n i : ℂ) + Complex.exp (-((0 : ℝ) : ℂ) * Complex.I) +
        mid n i + 1 ≠ 0 by simp)).comp (0 : ℝ) (hasDerivAt_circleAt i 0)
      rw [e]
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp).congr_deriv ?_
      simp
      norm_num
    have hd' : HasDerivAt (fun φ : ℝ => ((f ∘ chart (.rim i)) (circleAt i (Circle.exp φ))).re)
        (1 / 2) 0 := hd
    rw [hd'.deriv]
    norm_num
  · have h01 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
    have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), stemLine i ((t - 1) / t) ∈ collar n i := by
      have hc : ContinuousAt (fun t : ℝ => stemLine i ((t - 1) / t)) 1 :=
        (hasDerivAt_height i one_ne_zero).continuousAt
      refine nhdsWithin_le_nhds (hc.preimage_mem_nhds ((isOpen_collar i).mem_nhds ?_))
      simpa using mem_collar_of_eq_one (norm_stemLine_zero i)
    filter_upwards [hin, h01] with t ht ht'
    have hs : (t - 1) / t ≠ 0 := div_ne_zero (sub_ne_zero.2 ht'.2.ne) ht'.1.ne'
    rw [one_mul, stemAt_eq ⟨ht'.1.le, ht'.2.le⟩, trackAt_of_ne i ht'.1.ne',
      ← rimPoint_of_le (one_le_norm_stemLine i _).1, comp_apply,
      show chart (.rim i) (rimPoint i _) = _ from chart_param (k := .rim i) ht]
    simp only [f]
    rw [im_straighten, stemLine_add]
    refine div_pos ?_ (Complex.normSq_pos.2 fun e => by simpa using congrArg Complex.re e)
    simp [Complex.normSq_apply, hs]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

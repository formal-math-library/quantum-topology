/-
Functions of two points of the half-plane with simple poles along the orbits of a group.
-/
import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.DoublePole
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# Functions with simple poles along orbits

A function of two points of the half-plane that is continuous off the orbits of a cocompact group,
with at most simple poles along them, is locally integrable.  So its double integral over the
surface can be taken in any order, and it vanishes when the function is antisymmetric.

## Main definition

* `FurtherTheory.Faithful.IsPoleBounded`: the functions.

## Main results

* `FurtherTheory.Faithful.IsPoleBounded.locallyIntegrableOn`: local integrability in the second
  point.
* `FurtherTheory.Faithful.IsPoleBounded.integral_integral_eq_zero`: double integrals of
  antisymmetric functions.
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {X : Type*} [NormedAddCommGroup X]

/-- A function of two points of the half-plane that is continuous off the orbits of a group and has
at most simple poles along them. -/
structure IsPoleBounded (ι : Γ →* SL(2, ℝ)) (D : ℂ → ℂ → X) : Prop where
  continuousAt : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    ContinuousAt (fun p : ℂ × ℂ => D p.1 p.2) (z, w)
  exists_le : ∀ z ∈ upperHalfPlaneSet, ∀ γ, ∃ C, ∀ᶠ p : ℂ × ℂ in 𝓝 (z, moebius (ι γ) z),
    OffOrbit ι p.1 p.2 → ‖D p.1 p.2‖ ≤ C * ‖p.2 - moebius (ι γ) p.1‖⁻¹

/-- The pairs of points in different orbits are an open set. -/
theorem isOpen_offOrbit (h : IsProperCocompact ι) :
    IsOpen {p : ℂ × ℂ | p.1 ∈ upperHalfPlaneSet ∧ p.2 ∈ upperHalfPlaneSet ∧ OffOrbit ι p.1 p.2} :=
  isOpen_iff_mem_nhds.2 fun _ hp => hp.2.2.eventually_prod h hp.1 hp.2.1

/-- Almost all points are in another orbit. -/
theorem ae_offOrbit_right (h : IsProperCocompact ι) (z : ℂ) : ∀ᵐ w : ℂ, OffOrbit ι z w := by
  have := h.countable
  refine ae_all_iff.2 fun γ => ?_
  have h1 : ∀ᵐ w : ℂ, w ≠ moebius (ι γ) z := compl_mem_ae_iff.2 (measure_singleton _)
  exact h1.mono fun w hw e => hw e.symm

/-- Almost all pairs of points are in different orbits. -/
theorem ae_offOrbit (h : IsProperCocompact ι) : ∀ᵐ p : ℂ × ℂ, OffOrbit ι p.1 p.2 := by
  have := h.countable
  refine ae_all_iff.2 fun γ => ?_
  have hm : MeasurableSet {p : ℂ × ℂ | moebius (ι γ) p.1 ≠ p.2} :=
    (measurableSet_eq_fun ((measurable_moebius (ι γ)).comp measurable_fst) measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun z => ?_)
  have h1 : ∀ᵐ w : ℂ, w ≠ moebius (ι γ) z := compl_mem_ae_iff.2 (measure_singleton _)
  exact h1.mono fun w hw e => hw e.symm

/-- Simple poles along a curve are integrable. -/
theorem integrableOn_inv_norm_sub_prod {m : ℂ → ℂ} (hm : Measurable m) {A : Set ℂ}
    (hA : MeasurableSet A) (hA' : volume A ≠ ⊤) {M : ℝ} (hM : ∀ z ∈ A, ‖m z‖ ≤ M) (a : ℂ) (R : ℝ) :
    IntegrableOn (fun p : ℂ × ℂ => ‖p.2 - m p.1‖⁻¹) (A ×ˢ ball a R) := by
  have hmeas : Measurable fun p : ℂ × ℂ => ‖p.2 - m p.1‖⁻¹ :=
    (measurable_snd.sub (hm.comp measurable_fst)).norm.inv
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA'.lt_top⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun z => ComplementaryLemmas.PlaneIntegral.integrableOn_inv_norm_sub (m z) a R,
    Integrable.of_bound (hmeas.aestronglyMeasurable.norm.integral_prod_right')
      (∫ w in ball (0 : ℂ) (R + ‖a‖ + M), ‖w‖⁻¹)
      ((ae_restrict_iff' hA).2 (ae_of_all _ fun z hz => ?_))⟩
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [norm_inv, norm_norm]
  exact ComplementaryLemmas.PlaneIntegral.setIntegral_inv_norm_sub_le a _ (by gcongr; exact hM z hz)


/-- A function that is bounded by an integrable one near a point is integrable there. -/
theorem integrableAtFilter_of_le {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} {s A : Set Y} {f : Y → X} {g : Y → ℝ} {x : Y}
    (hf : AEStronglyMeasurable f (μ.restrict s)) (hs : IsOpen s) (hA : IsOpen A) (hx : x ∈ A)
    (hg : IntegrableOn g A μ) (h : ∀ᵐ y ∂μ, y ∈ A → ‖f y‖ ≤ g y) :
    IntegrableAtFilter f (𝓝[s] x) μ := by
  refine ⟨s ∩ A, Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hA.mem_nhds hx)), ?_⟩
  refine Integrable.mono' (hg.mono_set inter_subset_right)
    (hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    ((ae_restrict_iff' (hs.inter hA).measurableSet).2 (h.mono fun y hy hyA => hy hyA.2))

namespace IsPoleBounded

variable {D : ℂ → ℂ → X} (hD : IsPoleBounded ι D)

include hD

/-- The function is locally integrable in the second point. -/
theorem locallyIntegrableOn (h : IsProperCocompact ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    LocallyIntegrableOn (D z) upperHalfPlaneSet := by
  set O : Set ℂ := {w | w ∈ upperHalfPlaneSet ∧ OffOrbit ι z w} with hO
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun w hw => by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw.1, hw.2.eventually_right h hz hw.1]
      with u h1 h2 using ⟨h1, h2⟩
  have hcw : ∀ w ∈ O, ContinuousAt (D z) w := fun w hw =>
    (hD.continuousAt z hz w hw.1 hw.2).comp (f := fun w : ℂ => (z, w)) (by fun_prop)
  have hm : AEStronglyMeasurable (D z) (volume.restrict upperHalfPlaneSet) := by
    have e : (upperHalfPlaneSet : Set ℂ) =ᵐ[volume] O := by
      filter_upwards [ae_offOrbit_right h z] with w hw
      exact propext ⟨fun h => ⟨h, hw⟩, fun h => h.1⟩
    rw [Measure.restrict_congr_set e]
    exact ContinuousOn.aestronglyMeasurable (fun w hw => (hcw w hw).continuousWithinAt)
      hOo.measurableSet
  intro w hw
  by_cases hzw : OffOrbit ι z w
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hcw w ⟨hw, hzw⟩).norm.eventually_le_const (lt_add_one _))
    exact integrableAtFilter_of_le hm isOpen_upperHalfPlaneSet isOpen_ball (mem_ball_self hε)
      (integrableOn_const (by simp [measure_ball_lt_top.ne])) (ae_of_all _ hb)
  obtain ⟨γ, rfl⟩ : ∃ γ, moebius (ι γ) z = w := by simpa [OffOrbit] using hzw
  obtain ⟨C, hC⟩ := hD.exists_le z hz γ
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((Continuous.tendsto (f := fun w : ℂ => (z, w)) (by fun_prop) _).eventually hC)
  exact integrableAtFilter_of_le hm isOpen_upperHalfPlaneSet isOpen_ball (mem_ball_self hε)
    ((ComplementaryLemmas.PlaneIntegral.integrableOn_inv_norm_sub (moebius (ι γ) z) _ ε).const_mul C)
    ((ae_offOrbit_right h z).mono fun u hu hub => hb u hub hu)

/-- The function is locally integrable in both points. -/
theorem locallyIntegrableOn_prod (h : IsProperCocompact ι) :
    LocallyIntegrableOn (fun p : ℂ × ℂ => D p.1 p.2) (upperHalfPlaneSet ×ˢ upperHalfPlaneSet) := by
  have hU := isOpen_upperHalfPlaneSet.prod isOpen_upperHalfPlaneSet
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => D p.1 p.2)
      (volume.restrict (upperHalfPlaneSet ×ˢ upperHalfPlaneSet)) := by
    have e : (upperHalfPlaneSet ×ˢ upperHalfPlaneSet : Set (ℂ × ℂ)) =ᵐ[volume] {p : ℂ × ℂ |
        p.1 ∈ upperHalfPlaneSet ∧ p.2 ∈ upperHalfPlaneSet ∧ OffOrbit ι p.1 p.2} := by
      filter_upwards [ae_offOrbit h] with p hp
      exact propext ⟨fun h => ⟨h.1, h.2, hp⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [Measure.restrict_congr_set e]
    exact ContinuousOn.aestronglyMeasurable (fun p hp =>
      (hD.continuousAt p.1 hp.1 p.2 hp.2.1 hp.2.2).continuousWithinAt)
      (isOpen_offOrbit h).measurableSet
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  by_cases hzw : OffOrbit ι z w
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hD.continuousAt z hz w hw hzw).norm.eventually_le_const (lt_add_one _))
    exact integrableAtFilter_of_le hm hU isOpen_ball (mem_ball_self hε)
      (integrableOn_const (by simp [measure_ball_lt_top.ne])) (ae_of_all _ hb)
  obtain ⟨γ, rfl⟩ : ∃ γ, moebius (ι γ) z = w := by simpa [OffOrbit] using hzw
  obtain ⟨C, hC⟩ := hD.exists_le z hz γ
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ u in 𝓝 z, ‖moebius (ι γ) u‖ ≤ M :=
    ⟨_, ((differentiableAt_moebius (ι γ) hz).continuousAt.norm.eventually_le_const (lt_add_one _))⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hC.and (continuousAt_fst.eventually hM))
  rw [← ball_prod_same] at hb
  refine integrableAtFilter_of_le (A := ball z ε ×ˢ ball (moebius (ι γ) z) ε) hm hU
    (isOpen_ball.prod isOpen_ball) ⟨mem_ball_self hε, mem_ball_self hε⟩
    ((integrableOn_inv_norm_sub_prod (measurable_moebius (ι γ)) measurableSet_ball
      measure_ball_lt_top.ne (M := M) (fun u hu => ?_) _ ε).const_mul C)
    ((ae_offOrbit h).mono fun p hp hpb => (hb p hpb).1 hp)
  exact (hb (u, moebius (ι γ) z) ⟨hu, mem_ball_self hε⟩).2

/-- **The double integral of an antisymmetric function vanishes.** -/
theorem integral_integral_eq_zero [NormedSpace ℝ X] [CompleteSpace X] (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ)
    (hs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, D w z = -D z w) :
    ∫ z, χ z • ∫ w, χ w • D z w = 0 := by
  have hχc := hχ.hasCompactSupport
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc.isCompact
  have hint : Integrable (fun p : ℂ × ℂ => χ p.1 • χ p.2 • D p.1 p.2) (volume.prod volume) := by
    have h1 : IntegrableOn (fun p : ℂ × ℂ => D p.1 p.2) (K ×ˢ K) :=
      (hD.locallyIntegrableOn_prod h).integrableOn_compact_subset
        (prod_mono hχ.tsupport_subset hχ.tsupport_subset) (hKc.prod hKc)
    obtain ⟨C, hC⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχc
    have h2 : IntegrableOn (fun p : ℂ × ℂ => (χ p.1 * χ p.2) • D p.1 p.2) (K ×ˢ K) :=
      Integrable.smul_of_top_right h1 (memLp_top_of_bound (Continuous.aestronglyMeasurable
        ((hχ.contDiff.continuous.comp continuous_fst).mul (hχ.contDiff.continuous.comp
          continuous_snd))) (C * C) (ae_of_all _ fun p => by
            rw [norm_mul]
            exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC p.1))))
    have h3 : Integrable fun p : ℂ × ℂ => (χ p.1 * χ p.2) • D p.1 p.2 :=
      (integrableOn_iff_integrable_of_support_subset (s := K ×ˢ K) fun p hp =>
        ⟨subset_tsupport χ fun h => hp (by simp [h]),
          subset_tsupport χ fun h => hp (by simp [h])⟩).1 h2
    exact h3.congr (ae_of_all _ fun p => mul_smul _ _ _)
  have h1 := integral_integral_swap (f := fun z w => χ z • χ w • D z w) hint
  have h2 : ∀ z w, χ z • χ w • D z w = -(χ w • χ z • D w z) := fun z w => by
    by_cases hz : z ∈ upperHalfPlaneSet
    swap
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
    by_cases hw : w ∈ upperHalfPlaneSet
    swap
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hw (hχ.tsupport_subset hm)]
    rw [hs z hz w hw, smul_neg, smul_neg, neg_neg, smul_comm]
  have h3 : ∫ z, ∫ w, χ z • χ w • D z w = 0 := by
    have h4 : ∫ z, ∫ w, χ z • χ w • D z w = -∫ z, ∫ w, χ z • χ w • D z w := by
      conv_lhs => rw [h1]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      beta_reduce
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun z => h2 z w)
    have h5 : (2 : ℝ) • ∫ z, ∫ w, χ z • χ w • D z w = 0 := by
      rw [two_smul]
      nth_rw 1 [h4]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  simpa only [integral_smul] using h3

end IsPoleBounded


/-- Functions with a bound near the diagonal that change by a bounded factor under the group. -/
theorem IsPoleBounded.of_diag {D : ℂ → ℂ → X}
    (hc : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
      ContinuousAt (fun p : ℂ × ℂ => D p.1 p.2) (z, w))
    (hd : ∀ z ∈ upperHalfPlaneSet, ∃ C, ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), OffOrbit ι p.1 p.2 →
      ‖D p.1 p.2‖ ≤ C * ‖p.2 - p.1‖⁻¹)
    (hγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∃ C, ∀ᶠ u in 𝓝 z, ∀ w ∈ upperHalfPlaneSet,
      OffOrbit ι u w → ‖D u w‖ ≤ C * ‖D (moebius (ι γ) u) w‖) : IsPoleBounded ι D := by
  refine ⟨hc, fun z hz γ => ?_⟩
  obtain ⟨C, hC⟩ := hd _ (moebius_mem (ι γ) hz)
  obtain ⟨C', hC'⟩ := hγ γ z hz
  have hm : ContinuousAt (moebius (ι γ)) z := (differentiableAt_moebius (ι γ) hz).continuousAt
  have h1 : Tendsto (fun p : ℂ × ℂ => (moebius (ι γ) p.1, p.2)) (𝓝 (z, moebius (ι γ) z))
      (𝓝 (moebius (ι γ) z, moebius (ι γ) z)) :=
    (hm.comp (f := Prod.fst) (x := (z, moebius (ι γ) z)) continuousAt_fst).tendsto.prodMk_nhds
      continuousAt_snd.tendsto
  refine ⟨|C'| * C, ?_⟩
  filter_upwards [h1.eventually hC, continuousAt_fst.eventually hC',
    continuousAt_fst.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz),
    continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.mem_nhds (moebius_mem (ι γ) hz))]
    with p h2 h3 h4 h5 h6
  refine (h3 _ h5 h6).trans ((mul_le_mul_of_nonneg_right (le_abs_self C') (norm_nonneg _)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2 (h6.moebius_left h4 γ)) (abs_nonneg _)

/-- Functions that are bounded by a continuous multiple. -/
theorem IsPoleBounded.of_le {Y : Type*} [NormedAddCommGroup Y] {D : ℂ → ℂ → X}
    (hD : IsPoleBounded ι D) {D' : ℂ → ℂ → Y}
    (hc : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
      ContinuousAt (fun p : ℂ × ℂ => D' p.1 p.2) (z, w)) {M : ℂ → ℝ}
    (hM : ContinuousOn M upperHalfPlaneSet) (hDM : ∀ z ∈ upperHalfPlaneSet,
      ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w → ‖D' z w‖ ≤ M w * ‖D z w‖) :
    IsPoleBounded ι D' := by
  refine ⟨hc, fun z hz γ => ?_⟩
  have hz' := moebius_mem (ι γ) hz
  obtain ⟨C, hC⟩ := hD.exists_le z hz γ
  have hM' : ∀ᶠ w in 𝓝 (moebius (ι γ) z), |M w| ≤ |M (moebius (ι γ) z)| + 1 :=
    (hM.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hz')).abs.eventually_le_const (lt_add_one _)
  refine ⟨(|M (moebius (ι γ) z)| + 1) * C, ?_⟩
  filter_upwards [hC, continuousAt_snd.eventually hM',
    continuousAt_fst.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz),
    continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz')] with p h2 h3 h4 h5 h6
  refine (hDM _ h4 _ h5 h6).trans ?_
  rw [mul_assoc]
  exact mul_le_mul ((le_abs_self _).trans h3) (h2 h6) (norm_nonneg _) (by positivity)

end FurtherTheory.Faithful

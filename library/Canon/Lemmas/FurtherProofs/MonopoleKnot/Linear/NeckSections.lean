/-
Square integrals of fields on the necks of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SlicePairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Charge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative

/-!
# Square integrals over necks

The norm of a pair on a neck of a four-manifold is computed from the norms of its slices.  So
operators which act slice by slice are bounded if they are bounded on the slices, uniformly in the
time.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_deriv`: the derivative of the
  perturbation on a neck is a linear map on smooth pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.eLpNorm_le` and
  `FurtherProofs.MonopoleKnot.SpincBundle.eLpNorm_le_of_isEndSystem`: comparison of the norms on a
  neck and on the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.lintegral_le`: comparison of the norms on a slice.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MonopoleFloer Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u v w : M → PairSpace}

/-- Smooth paths on a neck, multiplied by the weight of a perturbation, are smooth fields. -/
theorem NeckTerm.isSmooth (N : S.NeckTerm) {z : ℝ → MonopoleFloer.Field N.datum.Slice}
    (hz : ∀ t ∈ N.times, ∃ z', IsSmoothFamily z' ∧ z =ᶠ[𝓝 t] z') (hv : ∀ t ∈ N.times, ∀ y,
      v (N.map (t, y)) = N.weight t • N.datum.pathEquiv (0, z) (t, y))
    (hv' : ∀ x ∉ N.map.target, v x = 0) : S.pairs.IsSmooth v := by
  have hs : N.support ⊆ N.map.target :=
    (image_mono (N.source_map ▸ prod_mono_left N.tsupport_weight_subset)).trans
      N.map.image_source_eq_target.subset
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ N.map.target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ := N.map.image_source_eq_target.symm ▸ hx
    have ht : t ∈ N.times := (N.source_map ▸ hp : (t, y) ∈ N.times ×ˢ univ).1
    obtain ⟨z', hz', h1⟩ := hz t ht
    refine ((isIdentification_pairs N.isIdentification_plus).isSmoothAt_comp_iff hp).1 ?_
    have h2 : N.datum.spinc.pairs.IsSmooth (N.datum.pathEquiv (0, fun t => N.weight t • z' t)) := by
      have h3 := isSmoothFamily_smul hz' N.contDiff_weight
      exact (isSmooth_toPath N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
        (c := 0)).2 (contMDiff_const.prodMk_space (h3.1.prodMk_space h3.2))
    refine (h2.isSmoothAt (t, y)).congr_of_eventuallyEq ?_
    filter_upwards [N.map.open_source.mem_nhds hp, continuousAt_fst.eventually h1] with q hq hq'
    rw [N.source_map] at hq
    refine (hv q.1 hq.1 q.2).trans ((toPath_smul _ _ _ 0 _ _ N.weight).symm.trans ?_)
    show toPath _ _ _ _ _ q = toPath _ _ _ _ _ q
    simp only [toPath, hq', Pi.zero_apply, smul_zero]
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [N.isClosed_image.isOpen_compl.mem_nhds fun h => hx (hs h)] with x' hx'
    by_cases h1 : x' ∈ N.map.target
    · obtain ⟨⟨t, y⟩, hp, rfl⟩ := N.map.image_source_eq_target.symm ▸ h1
      have ht : t ∈ N.times := (N.source_map ▸ hp : (t, y) ∈ N.times ×ˢ univ).1
      have h2 : N.weight t = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx' ⟨_, ⟨h, mem_univ y⟩, rfl⟩
      exact (hv t ht y).trans (by rw [h2, zero_smul, Pi.zero_apply])
    · exact hv' x' h1

/-- The perturbation at a point depends only on the slice through the point. -/
theorem Neck.term_congr (N : S.Neck) {β : ℝ → ℝ} {x : M} (h : x ∈ N.map.target →
    β (N.map.symm x).1 ≠ 0 → ∀ y, v (N.map ((N.map.symm x).1, y)) =
      w (N.map ((N.map.symm x).1, y))) : N.term β v x = N.term β w x := by
  by_cases hx : x ∈ N.map.target
  · by_cases h0 : β (N.map.symm x).1 = 0
    · simp [Neck.term, h0]
    · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := N.datum) (N.map.symm x)
      simp only [Neck.term, if_pos hx, hL, N.slice_congr (h hx h0)]
  · simp [Neck.term, hx]

private theorem norm_sq_pathEquiv (D : SliceDatum) (c : ℝ → D.Slice → ℝ)
    (z : ℝ → MonopoleFloer.Field D.Slice) (p : ℝ × D.Slice) : ‖D.pathEquiv (c, z) p‖ ^ 2 =
      c p.1 p.2 ^ 2 + (‖(z p.1).2 p.2‖ ^ 2 + 1 / 4 * ∑ i, (z p.1).1 p.2 i ^ 2) := by
  rw [← slicePair.norm_map, D.slicePair_pathEquiv, D.norm_toSection, ← real_inner_self_eq_norm_sq,
    inner_extendedSection, real_inner_self_eq_norm_sq]
  simp only [← sq]

private theorem ofReal_fieldNorm_sq (D : SliceDatum) {z : MonopoleFloer.Field D.Slice}
    (hz : IsSmoothField z) : ENNReal.ofReal (fieldNorm D.frame 0 z ^ 2) =
      ∫⁻ y, ENNReal.ofReal (‖z.2 y‖ ^ 2 + ∑ i, z.1 y i ^ 2) ∂frameVolume D.frame := by
  have h1 : Continuous fun y => ‖z.2 y‖ ^ 2 + ∑ i, z.1 y i ^ 2 :=
    (hz.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hz.1.continuous).pow 2)
  rw [fieldNorm_zero_sq, ofReal_integral_eq_lintegral_ofReal
    (integrable_frameVolume D.isLocalFrameOn h1) (.of_forall fun y => by positivity)]

/-- The norms of fields on a neck are compared through the norms of the slices. -/
theorem Neck.lintegral_le (N : S.Neck) (hw : S.pairs.IsSmooth w) {t : ℝ} (ht : t ∈ N.times)
    {z : MonopoleFloer.Field N.datum.Slice} (hz : IsSmoothField z)
    (hv : ∀ y, v (N.map (t, y)) = N.datum.pathEquiv (0, fun _ => z) (t, y)) {C : ℝ≥0}
    (h : fieldNorm N.datum.frame 0 z ≤ C * fieldNorm N.datum.frame 0 (N.slice w t)) :
    ∫⁻ y, ‖v (N.map (t, y))‖ₑ ^ 2 ∂frameVolume N.datum.frame ≤
      (2 * C) ^ 2 * ∫⁻ y, ‖w (N.map (t, y))‖ₑ ^ 2 ∂frameVolume N.datum.frame := by
  have h1 (v : PairSpace) : ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg v)]
  have h2 (y) : w (N.map (t, y)) = N.datum.pathEquiv (N.time w, N.slice w) (t, y) :=
    (N.toPath_time_slice w (t, y)).symm
  simp only [h1, hv, h2, norm_sq_pathEquiv]
  calc _ ≤ ENNReal.ofReal (fieldNorm N.datum.frame 0 z ^ 2) := by
        rw [ofReal_fieldNorm_sq N.datum hz]
        refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
        have h2 : 0 ≤ ∑ i, z.1 y i ^ 2 := by positivity
        simp only [Pi.zero_apply]
        linarith
    _ ≤ ENNReal.ofReal (C ^ 2 * fieldNorm N.datum.frame 0 (N.slice w t) ^ 2) := by
        rw [← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
    _ = C ^ 2 * ENNReal.ofReal (fieldNorm N.datum.frame 0 (N.slice w t) ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow C.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
        rw [ofReal_fieldNorm_sq N.datum (N.isSmoothField_slice hw ht), mul_pow, mul_comm (2 ^ 2),
          mul_assoc, ← lintegral_const_mul' (2 ^ 2) _ (by simp)]
        refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
        rw [show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (N.time w t y), sq_nonneg ‖(N.slice w t).2 y‖]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The derivative of the perturbation** on a neck is a linear map on smooth fields. -/
theorem NeckTerm.exists_deriv (N : S.NeckTerm) (hu : S.pairs.IsSmooth u) :
    ∃ A : S.pairs.smoothSections →ₗ[ℝ] (M → PairSpace), ∀ w, S.pairs.IsSmooth (A w) ∧
      ∀ x, HasDerivAt (fun s : ℝ => N.term N.weight (u + s • w.1) x) (A w x) 0 := by
  classical
  have hw (w : S.pairs.smoothSections) : S.pairs.IsSmooth w.1 := w.2.choose_spec.isSmooth
  let D (w : S.pairs.smoothSections) (t : ℝ) : MonopoleFloer.Field N.datum.Slice :=
    fieldDerivative N.datum.perturbation ![N.slice w.1 t] (N.slice u t)
  have hp {x : M} (hx : x ∈ N.map.target) : (N.map.symm x).1 ∈ N.times :=
    (N.source_map ▸ N.map.map_target hx : N.map.symm x ∈ N.times ×ˢ univ).1
  let A : S.pairs.smoothSections →ₗ[ℝ] (M → PairSpace) :=
    { toFun := fun w x => if x ∈ N.map.target then
        N.weight (N.map.symm x).1 • N.datum.pathEquiv (0, D w) (N.map.symm x) else 0
      map_add' := fun w w' => funext fun x => by
        by_cases hx : x ∈ N.map.target
        · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := N.datum) (N.map.symm x)
          have h1 : D (w + w') (N.map.symm x).1 = D w (N.map.symm x).1 + D w' (N.map.symm x).1 :=
            (congrArg (fun h => fieldDerivative N.datum.perturbation ![h] _)
              (N.slice_add w.1 w'.1 _)).trans (IsSmoothMap.fieldDerivative_add N.datum.isTame.smooth
                (N.isSmoothField_slice hu (hp hx)) (N.isSmoothField_slice (hw w) (hp hx))
                  (N.isSmoothField_slice (hw w') (hp hx)))
          simp only [if_pos hx, Pi.add_apply, ← smul_add, hL, h1, ← map_add]
          rfl
        · simp only [if_neg hx, Pi.add_apply, add_zero]
      map_smul' := fun c w => funext fun x => by
        by_cases hx : x ∈ N.map.target
        · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := N.datum) (N.map.symm x)
          have h1 : D (c • w) (N.map.symm x).1 = c • D w (N.map.symm x).1 :=
            (congrArg (fun h => fieldDerivative N.datum.perturbation ![h] _)
              (N.slice_smul c w.1 _)).trans (IsSmoothMap.fieldDerivative_smul N.datum.isTame.smooth
                (N.isSmoothField_slice hu (hp hx)) (N.isSmoothField_slice (hw w) (hp hx)) c)
          simp only [if_pos hx, Pi.smul_apply, RingHom.id_apply, smul_comm c, hL, h1, ← map_smul]
          rfl
        · simp only [if_neg hx, Pi.smul_apply, smul_zero] }
  refine ⟨A, fun w => ⟨N.isSmooth (z := D w) (fun t ht => ?_) (fun t ht y => ?_) fun x hx =>
    if_neg hx, fun x => ?_⟩⟩
  · obtain ⟨z, hz, h1⟩ := N.exists_isSmoothFamily hu isCompact_singleton (singleton_subset_iff.2 ht)
    obtain ⟨z', hz', h2⟩ := N.exists_isSmoothFamily (hw w) isCompact_singleton
      (singleton_subset_iff.2 ht)
    rw [nhdsSet_singleton] at h1 h2
    have h3 := isSmoothFamily_fieldDerivative N.datum.isTame.smooth (h := fun _ : Fin 1 => z')
      (fun _ => hz') hz
    refine ⟨_, h3, ?_⟩
    filter_upwards [h1, h2] with s hs hs'
    rw [hs, hs']
    exact congrArg (fieldDerivative N.datum.perturbation · _) (funext fun i => by fin_cases i; rfl)
  · have h1 : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, mem_univ y⟩
    refine (if_pos (N.map.map_source h1)).trans ?_
    rw [N.map.left_inv h1]
  · by_cases hx : x ∈ N.map.target
    · obtain ⟨⟨t, y⟩, h1, rfl⟩ := N.map.image_source_eq_target.symm ▸ hx
      have ht : t ∈ N.times := (N.source_map ▸ h1 : (t, y) ∈ N.times ×ˢ univ).1
      refine (N.hasDerivAt_term N.weight hu (hw w) ht y).congr_deriv (Eq.symm ?_)
      refine (if_pos (N.map.map_source h1)).trans ?_
      rw [N.map.left_inv h1]
    · refine ((hasDerivAt_const (0 : ℝ) (0 : PairSpace)).congr_deriv
        (if_neg hx).symm).congr_of_eventuallyEq (.of_forall fun s => if_neg hx)

/-- Integrals over a neck are integrals over the times and the slices. -/
theorem Neck.setLIntegral_target (N : S.Neck) {g : M → ℝ≥0∞} (hg : AEMeasurable g T.volume) :
    ∫⁻ x in N.map.target, g x ∂T.volume =
      ∫⁻ t in N.times, ∫⁻ y, g (N.map (t, y)) ∂frameVolume N.datum.frame := by
  have hj := N.isIdentification_plus.toIsIdentification
  have : SecondCountableTopology N.datum.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.datum.Slice
  have := SeibergWitten.isFiniteMeasure_frameVolume N.datum.isLocalFrameOn
  have hμ : N.datum.metric.cylinder.volume.restrict N.map.source =
      (volume.restrict N.times).prod (frameVolume N.datum.frame) := by
    rw [N.source_map, MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  have h1 : AEMeasurable (fun p => g (N.map p))
      ((volume.restrict N.times).prod (frameVolume N.datum.frame)) := by
    rw [← hμ]
    refine AEMeasurable.comp_aemeasurable ?_ hj.aemeasurable
    rw [hj.map_restrict]
    exact hg.restrict
  rw [← hj.lintegral_comp hg, hμ, lintegral_prod _ h1]

private theorem eLpNorm_two_sq {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W]
    {μ : Measure α} (f : α → W) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

/-- **Square integrals over a neck** are compared slice by slice. -/
private theorem Neck.setLIntegral_le (N : S.Neck) (hv : AEStronglyMeasurable v T.volume)
    (hw : AEStronglyMeasurable w T.volume) {C : ℝ≥0}
    (h : ∀ t ∈ N.times, ∫⁻ y, ‖v (N.map (t, y))‖ₑ ^ 2 ∂frameVolume N.datum.frame ≤
      C ^ 2 * ∫⁻ y, ‖w (N.map (t, y))‖ₑ ^ 2 ∂frameVolume N.datum.frame) :
    ∫⁻ x in N.map.target, ‖v x‖ₑ ^ 2 ∂T.volume ≤
      C ^ 2 * ∫⁻ x in N.map.target, ‖w x‖ₑ ^ 2 ∂T.volume := by
  rw [N.setLIntegral_target (hv.enorm.pow_const 2), N.setLIntegral_target (hw.enorm.pow_const 2),
    ← lintegral_const_mul' _ _ (by simp)]
  exact setLIntegral_mono' N.isOpen_times.measurableSet h

/-- The norms of fields on a neck are compared slice by slice. -/
theorem Neck.eLpNorm_le (N : S.Neck) (hv : AEStronglyMeasurable v T.volume)
    (hw : AEStronglyMeasurable w T.volume) {C : ℝ≥0} (h0 : ∀ x ∉ N.map.target, v x = 0)
    (h : ∀ t ∈ N.times, ∫⁻ y, ‖v (N.map (t, y))‖ₑ ^ 2 ∂frameVolume N.datum.frame ≤
      C ^ 2 * ∫⁻ y, ‖w (N.map (t, y))‖ₑ ^ 2 ∂frameVolume N.datum.frame) :
    eLpNorm v 2 T.volume ≤ C * eLpNorm w 2 T.volume := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq, ← setLIntegral_eq_of_support_subset fun x hx =>
    by_contra fun h => hx (by simp [h0 x h])]
  exact (N.setLIntegral_le hv hw h).trans (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))

/-- The norms of fields on the ends are compared slice by slice. -/
theorem eLpNorm_le_of_isEndSystem {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hv : AEStronglyMeasurable v T.volume)
    (hw : AEStronglyMeasurable w T.volume) {C : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (h0 : ∀ x, τ x ≤ R → v x = 0) (h1 : ∀ k t, R < (Φ k).sign * t →
      ∫⁻ y, ‖v ((Φ k).map (t, y))‖ₑ ^ 2 ∂frameVolume (Φ k).datum.frame ≤
        C ^ 2 * ∫⁻ y, ‖w ((Φ k).map (t, y))‖ₑ ^ 2 ∂frameVolume (Φ k).datum.frame) :
    eLpNorm v 2 T.volume ≤ C * eLpNorm w 2 T.volume := by
  have h2 (f : M → ℝ≥0∞) : ∫⁻ x in {x | 0 < τ x}, f x ∂T.volume =
      ∑' k, ∫⁻ x in (Φ k).map.target, f x ∂T.volume := by
    rw [← h.iUnion_target]
    exact lintegral_iUnion (fun k => (Φ k).map.open_target.measurableSet) h.disjoint f
  have h3 : Function.support (fun x => ‖v x‖ₑ ^ 2) ⊆ {x | 0 < τ x} := fun x hx =>
    (lt_of_not_ge fun h => hx (by simp [h0 x (h.trans hR)]) : 0 < τ x)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq, ← setLIntegral_eq_of_support_subset h3, h2]
  refine (ENNReal.tsum_le_tsum fun k => (Φ k).setLIntegral_le (C := C) hv hw
    fun t ht => ?_).trans ?_
  · rcases lt_or_ge R ((Φ k).sign * t) with h3 | h3
    · exact h1 k t h3
    · have h4 (y) : v ((Φ k).map (t, y)) = 0 :=
        h0 _ ((h.apply_map k (t, y) ((Φ k).source_map ▸ ⟨ht, trivial⟩)).trans_le h3)
      simp [h4]
  · rw [ENNReal.tsum_mul_left, ← h2]
    exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

end FurtherProofs.MonopoleKnot.SpincBundle

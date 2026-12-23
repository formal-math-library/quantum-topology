/-
Integrals over a cylinder in the charts of its slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Volume

/-!
# Integrals over a cylinder in charts

Over compact subsets of a chart of a closed manifold without singular set the Riemannian volume is
comparable to the volume of space, and so are the integrals over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_lintegral_chart_le`,
  `FurtherProofs.InstantonKnot.Official.exists_lintegral_image_le`: the two estimates.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {A : BifoldAtlas n I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {C : Set (Coord n)} (hC : IsCompact C)
  (hCi : C ⊆ A.domain i)

/-- Integrals over a product with the image of a measure. -/
theorem lintegral_prod_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [SFinite μ] {ψ : X → Y} (hψ : AEMeasurable ψ μ) {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(Measure.prod volume (μ.map ψ)) =
      ∫⁻ q, f (q.1, ψ q.2) ∂(Measure.prod volume μ) := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod (fun q : ℝ × X => f (q.1, ψ q.2))
    (hf.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (hψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))]
  exact lintegral_congr fun t => lintegral_map' (hf.comp measurable_prodMk_left).aemeasurable hψ

/-- The image of a larger measure is larger. -/
private theorem map_le_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    (h : μ ≤ ν) {f : X → Y} (hf : AEMeasurable f ν) : μ.map f ≤ ν.map f :=
  Measure.le_iff.2 fun s hs => by
    rw [Measure.map_apply_of_aemeasurable (hf.mono_measure h) hs,
      Measure.map_apply_of_aemeasurable hf hs]
    exact h _

/-- The volume of the cylinder over a closed manifold. -/
private theorem volume_cylinder (T : MetricFrame I M n) :
    T.cylinder.volume = Measure.prod volume T.volume :=
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  T.volume_cylinder

include hC hCi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The density of the volume in a chart is bounded above and below over compact sets. -/
theorem exists_det_gram_le : ∃ K : ℝ≥0, ∀ x ∈ C, ENNReal.ofReal √(g.gram i x).det ≤ K ∧
    1 ≤ K * ENNReal.ofReal √(g.gram i x).det := by
  have h : ContinuousOn (fun x => √(g.gram i x).det) C :=
    ((continuous_id.matrix_det (R := ℝ) (n := Fin n)).comp_continuousOn (continuousOn_pi.2 fun μ =>
      continuousOn_pi.2 fun ν => (g.contDiffOn_gram i μ ν).continuousOn.mono hCi)).sqrt
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn h
  obtain ⟨δ, hδ, h'⟩ := hC.exists_forall_le' h fun x hx =>
    Real.sqrt_pos.2 (g.posDef_gram i x (hCi hx)).det_pos
  refine ⟨b.toNNReal + δ.toNNReal⁻¹, fun x hx => ⟨ENNReal.coe_le_coe.2 ((Real.toNNReal_le_toNNReal
    ((le_abs_self _).trans (hb x hx))).trans le_self_add), ?_⟩⟩
  have h1 := (inv_mul_cancel₀ (Real.toNNReal_pos.2 hδ).ne').symm.trans_le
    (mul_le_mul' (le_add_self (b := b.toNNReal)) (Real.toNNReal_le_toNNReal (h' x hx)))
  rwa [ENNReal.ofReal, ← ENNReal.coe_mul, ENNReal.one_le_coe_iff]

/-- Over compact sets a chart carries the volume of space to a multiple of the Riemannian volume at
most. -/
theorem exists_map_chart_le : ∃ K : ℝ≥0, (volume.restrict C).map (A.chart i) ≤
    K • (frameCover (I := I) g ho hA).toMetricFrame.volume := by
  obtain ⟨K, hK⟩ := exists_det_gram_le g hC hCi
  have hc : ContinuousOn (A.chart i) (A.domain i) := fun y hy =>
    (A.contMDiffAt_chart i y hy (isFree_of_mem_domain hy)).continuousAt.continuousWithinAt
  have hD := (A.isOpen_domain i).measurableSet
  set ν := (volume.restrict (A.domain i)).withDensity fun x => ENNReal.ofReal √(g.gram i x).det
  have h : volume.restrict C ≤ K • ν := Measure.le_iff.2 fun s hs => by
    rw [Measure.restrict_apply hs]
    calc volume (s ∩ C) = ∫⁻ _ in s ∩ C, 1 := by simp
      _ ≤ ∫⁻ x in s ∩ C, K * ENNReal.ofReal √(g.gram i x).det :=
        setLIntegral_mono' (hs.inter hC.measurableSet) fun x hx => (hK x hx.2).2
      _ ≤ K * ν s := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, withDensity_apply _ hs,
          Measure.restrict_restrict hs]
        exact mul_le_mul' le_rfl (lintegral_mono_set (inter_subset_inter_right s hCi))
  refine ⟨K, (map_le_map h ?_).trans ?_⟩
  · exact ((hc.aemeasurable hD).mono_ac (withDensity_absolutelyContinuous _ _)).smul_measure _
  · rw [Measure.map_smul, map_withDensity_chart g ho hA i]
    exact Measure.le_iff'.2 fun s => mul_le_mul' le_rfl (Measure.restrict_le_self s)

/-- Over compact sets the Riemannian volume is at most a multiple of the volume of space. -/
theorem exists_volume_image_le [T2Space M] : ∃ K : ℝ≥0,
    (frameCover (I := I) g ho hA).toMetricFrame.volume.restrict (A.chart i '' C) ≤
      K • (volume.restrict C).map (A.chart i) := by
  obtain ⟨K, hK⟩ := exists_det_gram_le g hC hCi
  have hc : ContinuousOn (A.chart i) (A.domain i) := fun y hy =>
    (A.contMDiffAt_chart i y hy (isFree_of_mem_domain hy)).continuousAt.continuousWithinAt
  have hD := (A.isOpen_domain i).measurableSet
  set ν := (volume.restrict (A.domain i)).withDensity fun x => ENNReal.ofReal √(g.gram i x).det
  have h : ν.restrict C ≤ K • volume.restrict C := Measure.le_iff.2 fun s hs => by
    rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter hC.measurableSet),
      Measure.restrict_restrict_of_subset (inter_subset_right.trans hCi)]
    refine (setLIntegral_mono' (hs.inter hC.measurableSet) fun x hx => (hK x hx.2).1).trans_eq ?_
    rw [setLIntegral_const, Measure.smul_apply, Measure.restrict_apply hs]
    rfl
  have hS : MeasurableSet (A.chart i '' C) := (hC.image_of_continuousOn (hc.mono hCi)).measurableSet
  have hψ : AEMeasurable (A.chart i) ν :=
    (hc.aemeasurable hD).mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨K, Measure.le_iff.2 fun s hs => ?_⟩
  have h1 : s ∩ A.chart i '' C ∩ A.chart i '' A.domain i = s ∩ A.chart i '' C :=
    inter_eq_left.2 (inter_subset_right.trans (image_mono hCi))
  have h2 : A.chart i ⁻¹' (s ∩ A.chart i '' C) ∩ A.domain i = A.chart i ⁻¹' s ∩ C := by
    refine subset_antisymm ?_ fun x hx => ⟨⟨hx.1, x, hx.2, rfl⟩, hCi hx.2⟩
    rintro x ⟨⟨hx, y, hy, e⟩, hxi⟩
    exact ⟨hx, injOn_chart (hA i) (fun x hx => isFree_of_mem_domain hx) (hCi hy) hxi e ▸ hy⟩
  have h3 : ν.restrict (A.domain i) = ν := by
    rw [restrict_withDensity hD, Measure.restrict_restrict_of_subset subset_rfl]
  rw [Measure.restrict_apply hs, ← h1, ← Measure.restrict_apply (hs.inter hS),
    ← map_withDensity_chart g ho hA i, Measure.map_apply_of_aemeasurable hψ (hs.inter hS), ← h3,
    Measure.restrict_apply' hD, h2, ← Measure.restrict_apply' hC.measurableSet, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable ((hc.mono hCi).aemeasurable hC.measurableSet) hs]
  exact h _

/-- **Integrals in a chart** are at most multiples of integrals over the cylinder. -/
theorem exists_lintegral_chart_le : ∃ K : ℝ≥0, ∀ f : ℝ × M → ℝ≥0∞, Measurable f →
    ∫⁻ q in univ ×ˢ C, f (q.1, A.chart i q.2) ≤
      K * ∫⁻ q, f q ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume := by
  obtain ⟨K, hK⟩ := exists_map_chart_le (I := I) g ho hA hC hCi
  have hc : ContinuousOn (A.chart i) C := fun y hy => (A.contMDiffAt_chart i y (hCi hy)
    (isFree_of_mem_domain (hCi hy))).continuousAt.continuousWithinAt
  refine ⟨K, fun f hf => ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_prod_map (hc.aemeasurable hC.measurableSet) hf, volume_cylinder]
  refine (lintegral_mono' (Measure.prod_mono le_rfl hK) le_rfl).trans_eq ?_
  rw [show K • _ = (K : ℝ≥0∞) • _ from rfl, Measure.prod_smul_right, lintegral_smul_measure,
    smul_eq_mul]

/-- **Integrals over the cylinder** over compact sets are at most multiples of integrals in a
chart. -/
theorem exists_lintegral_image_le [T2Space M] :
    ∃ K : ℝ≥0, ∀ f : ℝ × M → ℝ≥0∞, Measurable f →
    ∫⁻ q in univ ×ˢ (A.chart i '' C), f q
      ∂(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume ≤
        K * ∫⁻ q in univ ×ˢ C, f (q.1, A.chart i q.2) := by
  obtain ⟨K, hK⟩ := exists_volume_image_le (I := I) g ho hA hC hCi
  have hc : ContinuousOn (A.chart i) C := fun y hy => (A.contMDiffAt_chart i y (hCi hy)
    (isFree_of_mem_domain (hCi hy))).continuousAt.continuousWithinAt
  refine ⟨K, fun f hf => ?_⟩
  rw [volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_prod_map (hc.aemeasurable hC.measurableSet) hf]
  refine (lintegral_mono' (Measure.prod_mono le_rfl hK) le_rfl).trans_eq ?_
  rw [show K • _ = (K : ℝ≥0∞) • _ from rfl, Measure.prod_smul_right, lintegral_smul_measure,
    smul_eq_mul]

end FurtherProofs.InstantonKnot.Official

/-
Components of sections over a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.ComponentNorms

/-!
# Components of sections over a cylinder

The slices of a section over a cylinder over an orbifold may be given by their components in a
chart.  Then the section is smooth where these components are, and over the whole line their norms
and those of the section bound each other.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsReadAt.isSmoothAt_iff`: smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.IsReadAt.cylinder`: components over a cylinder.
* `FurtherProofs.Orbifold.MetricBundle.exists_lintegral_slices_le`,
  `FurtherProofs.Orbifold.MetricBundle.exists_lintegral_cylinder_le`: the two bounds.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

section Translates

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {C : Set Y}

/-- Integrals over translated parts of a cylinder. -/
private theorem lintegral_translate (f : ℝ × Y → ℝ≥0∞) (n : ℤ) :
    ∫⁻ p in Ico 0 1 ×ˢ C, f (p.1 + n, p.2) ∂(volume : Measure ℝ).prod ν =
      ∫⁻ p in Ico (n : ℝ) (n + 1) ×ˢ C, f p ∂(volume : Measure ℝ).prod ν := by
  have h1 : MeasurePreserving (fun p : ℝ × Y => (p.1 + n, p.2)) ((volume : Measure ℝ).prod ν)
      ((volume : Measure ℝ).prod ν) := (measurePreserving_add_right volume (n : ℝ)).prod (.id ν)
  have h2 : Ico 0 1 ×ˢ C =
      (fun p : ℝ × Y => (p.1 + n, p.2)) ⁻¹' (Ico (n : ℝ) (n + 1) ×ˢ C) := by
    ext p
    simp [add_comm (n : ℝ) 1]
  rw [h2]
  exact h1.setLIntegral_comp_preimage_emb
    ((MeasurableEquiv.addRight (n : ℝ)).prodCongr (.refl Y)).measurableEmbedding f _

/-- An integral over a cylinder is the sum of the integrals over the parts of length one. -/
private theorem tsum_lintegral_translate (hC : MeasurableSet C) (f : ℝ × Y → ℝ≥0∞) :
    ∑' n : ℤ, ∫⁻ p in Ico 0 1 ×ˢ C, f (p.1 + n, p.2) ∂(volume : Measure ℝ).prod ν =
      ∫⁻ p in univ ×ˢ C, f p ∂(volume : Measure ℝ).prod ν := by
  simp only [lintegral_translate]
  rw [← iUnion_Ico_intCast ℝ, iUnion_prod_const]
  exact (lintegral_iUnion (fun n => measurableSet_Ico.prod hC) (fun n n' hn =>
    Disjoint.set_prod_left (pairwise_disjoint_Ico_intCast ℝ hn) _ _) f).symm

private theorem le_tsum_lintegral_translate (f : ℝ × Y → ℝ≥0∞) :
    ∫⁻ p in univ ×ˢ C, f p ∂(volume : Measure ℝ).prod ν ≤
      ∑' n : ℤ, ∫⁻ p in Ico 0 1 ×ˢ C, f (p.1 + n, p.2) ∂(volume : Measure ℝ).prod ν := by
  simp only [lintegral_translate]
  rw [← iUnion_Ico_intCast ℝ, iUnion_prod_const]
  exact lintegral_iUnion_le _ f

end Translates

/-- The derivatives of a translated function. -/
private theorem iteratedFDeriv_comp_add_fst {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ × E → G) (l : ℕ) (r : ℝ) (p : ℝ × E) :
    iteratedFDeriv ℝ l f (p.1 + r, p.2) = iteratedFDeriv ℝ l (fun p => f (p.1 + r, p.2)) p := by
  have h (p : ℝ × E) : (p.1 + r, p.2) = p + (r, 0) := Prod.ext rfl (add_zero _).symm
  simp only [h]
  exact (iteratedFDeriv_comp_add_right l (r, 0) p).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {ι κ : Type*} {s : ι → X → V} {c : E → X} {a : ι → E → G}

namespace IsReadAt

variable {z : E} (h : F.IsReadAt s c a z)
include h

/-- **The components of the slices** of a section over a cylinder. -/
theorem cylinder (q : κ → ℝ → ι) (t : ℝ) :
    F.cylinder.IsReadAt (fun u p => s (q u p.1) p.2) (Prod.map id c)
      (fun u p => a (q u p.1) p.2) (t, z) := by
  obtain ⟨φ, L, L', ⟨Φ, hz, hΦ⟩, h2, h3, h4, h5⟩ := h
  refine ⟨Prod.map id φ, fun p => L p.2, fun p => L' p.2, ⟨⟨(PartialEquiv.refl ℝ).prod
    Φ.toPartialEquiv, isOpen_univ.prod Φ.open_source, isOpen_univ.prod Φ.open_target, ?_, ?_⟩,
      ⟨mem_univ t, hz⟩, fun p hp => Prod.ext rfl (hΦ hp.2)⟩, Prod.ext rfl h2,
        h3.comp (t, z) contDiffAt_snd, h4.comp (t, z) contDiffAt_snd, ?_⟩
  · exact contDiff_fst.contMDiff.contMDiffOn.prodMk
      (Φ.contMDiffOn_toFun.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  · exact contMDiffOn_fst.prodMk_space
      (Φ.contMDiffOn_invFun.comp contMDiffOn_snd fun p hp => hp.2)
  · filter_upwards [continuousAt_snd.eventually h5] with p hp
    exact ⟨Prod.ext rfl hp.1, fun u => hp.2 (q u p.1)⟩

/-- **A section is smooth** where its components are. -/
theorem isSmoothAt_iff [FiniteDimensional ℝ V] (u : ι) :
    F.IsSmoothAt (s u) (c z) ↔ ContDiffAt ℝ ∞ (a u) z := by
  obtain ⟨φ, L, L', ⟨Φ, hz, hΦ⟩, hφ, hL, hL', h⟩ := h
  set k := T.cover.index (lift (c z) : Cover I X)
  set r := F.cover.read k (s u ∘ proj)
  have hφz : Φ z = lift (c z) := (hΦ hz).symm.trans hφ
  have h1 : F.IsSmoothAt (s u) (c z) ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ r (Φ z) := by
    rw [hφz]
    exact InstantonKnot.MetricBundle.isSmoothAt_iff (T.cover.mem_source_index _)
  have hs := Φ.open_source.mem_nhds hz
  rw [h1]
  refine ⟨fun hr => ?_, fun ha => ?_⟩
  · refine (hL.clm_apply (hr.comp z (Φ.contMDiffOn_toFun.contMDiffAt hs)).contDiffAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [h, hs] with y hy hys
    rw [(hy.2 u).1, Function.comp_apply, ← hΦ hys]
  · have hi := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))
    refine ((hL'.clm_apply ha).contMDiffAt.comp_of_eq hi (Φ.left_inv hz)).congr_of_eventuallyEq ?_
    have ht := Φ.open_target.mem_nhds (Φ.map_source hz)
    filter_upwards [(hi.continuousAt.tendsto.mono_right
      (congrArg 𝓝 (Φ.left_inv hz)).le).eventually h, ht] with w hw hwt
    have h2 : φ (Φ.invFun w) = w := (hΦ (Φ.map_target hwt)).trans (Φ.right_inv hwt)
    exact (congrArg r h2).symm.trans (hw.2 u).2

end IsReadAt

variable [I.Boundaryless] [FiniteDimensional ℝ V] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {K : Set E}

/-- **The norms of the components** over a compact set are bounded by those of the sections over
the cylinder. -/
theorem exists_lintegral_slices_le (hK : IsCompact K) (h : ∀ z ∈ K, F.IsReadAt s c a z)
    (q : κ → ℝ → ι) (hs : ∀ u, F.cylinder.IsSmooth fun p => s (q u p.1) p.2) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u, ∑ l ∈ Finset.range (m + 1), ∫⁻ p in univ ×ˢ K,
      ‖iteratedFDeriv ℝ l (fun p : ℝ × E => a (q u p.1) p.2) p‖ₑ ^ 2 ∂(volume : Measure ℝ).prod μ ≤
        C * ∫⁻ p, F.cylinder.orderSize m (fun p => s (q u p.1) p.2) p ^ 2 ∂T.cylinder.volume := by
  let q' (u : κ × ℤ) (t : ℝ) : ι := q u.1 (t + u.2)
  obtain ⟨C, hC⟩ := F.cylinder.exists_lintegral_components_le (μ := (volume : Measure ℝ).prod μ)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK) (fun z hz => (h z.2 hz.2).cylinder q' z.1)
    (fun u => (hs u.1).comp_add u.2) m
  refine ⟨C, fun u => ?_⟩
  calc _ = ∑' n : ℤ, ∑ l ∈ Finset.range (m + 1), ∫⁻ p in Ico 0 1 ×ˢ K, ‖iteratedFDeriv ℝ l
          (fun p : ℝ × E => a (q' (u, n) p.1) p.2) p‖ₑ ^ 2 ∂(volume : Measure ℝ).prod μ := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun l _ => (tsum_lintegral_translate hK.measurableSet
          _).symm.trans (tsum_congr fun n => lintegral_congr fun p => ?_)
        rw [iteratedFDeriv_comp_add_fst]
    _ ≤ ∑' n : ℤ, C * ∫⁻ p in Ico 0 1 ×ˢ univ, F.cylinder.orderSize m
          (fun p => s (q' (u, n) p.1) p.2) p ^ 2 ∂T.cylinder.volume := by
        refine ENNReal.tsum_le_tsum fun n => (Finset.sum_le_sum fun l _ =>
          lintegral_mono_set fun p hp => ?_).trans (hC (u, n) _ (measurableSet_Ico.prod .univ))
        exact ⟨⟨Ico_subset_Icc_self hp.1, hp.2⟩, hp.1, mem_univ _⟩
    _ = _ := by
        rw [ENNReal.tsum_mul_left, T.volume_cylinder, ← setLIntegral_univ, ← univ_prod_univ,
          ← tsum_lintegral_translate .univ]
        exact congrArg _ (tsum_congr fun n => lintegral_congr fun p =>
          congrArg (· ^ 2) (orderSize_comp_add (hs u) m n p))

/-- **The norms of the sections over the cylinder** over the image of a compact set are bounded by
those of the components. -/
theorem exists_lintegral_cylinder_le {D : Set E} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (h : ∀ z ∈ D, F.IsReadAt s c a z) (q : κ → ℝ → ι)
    (hs : ∀ u, F.cylinder.IsSmooth fun p => s (q u p.1) p.2) (m : ℕ) :
    ∃ K' ⊆ D, IsCompact K' ∧ ∃ C : ℝ≥0, ∀ u, ∫⁻ p in univ ×ˢ (c '' K),
      F.cylinder.orderSize m (fun p => s (q u p.1) p.2) p ^ 2 ∂T.cylinder.volume ≤
        C * ∑ l ∈ Finset.range (m + 1), ∫⁻ p in univ ×ˢ K',
          ‖iteratedFDeriv ℝ l (fun p : ℝ × E => a (q u p.1) p.2) p‖ₑ ^ 2
            ∂(volume : Measure ℝ).prod μ := by
  let q' (u : κ × ℤ) (t : ℝ) : ι := q u.1 (t + u.2)
  obtain ⟨L, hLD, hL, C, hC⟩ := F.cylinder.exists_lintegral_orderSize_le
    (μ := (volume : Measure ℝ).prod μ) (isOpen_univ.prod hD)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK) (prod_mono (subset_univ _) hKD)
    (fun z hz => (h z.2 hz.2).cylinder q' z.1) (fun u => (hs u.1).comp_add u.2) m
  refine ⟨Prod.snd '' L, image_subset_iff.2 fun z hz => (hLD hz).2, hL.image continuous_snd, C,
    fun u => ?_⟩
  calc _ ≤ ∑' n : ℤ, ∫⁻ p in Ico 0 1 ×ˢ (c '' K), F.cylinder.orderSize m
          (fun p => s (q' (u, n) p.1) p.2) p ^ 2 ∂T.cylinder.volume := by
        rw [T.volume_cylinder]
        refine (le_tsum_lintegral_translate _).trans_eq (tsum_congr fun n => lintegral_congr
          fun p => congrArg (· ^ 2) (orderSize_comp_add (hs u) m n p).symm)
    _ ≤ ∑' n : ℤ, C * ∑ l ∈ Finset.range (m + 1), ∫⁻ p in Ico 0 1 ×ˢ (Prod.snd '' L),
          ‖iteratedFDeriv ℝ l (fun p : ℝ × E => a (q' (u, n) p.1) p.2) p‖ₑ ^ 2
            ∂(volume : Measure ℝ).prod μ := by
        refine ENNReal.tsum_le_tsum fun n => (lintegral_mono_set ?_).trans
          ((hC (u, n) _ (measurableSet_Ico.prod .univ)).trans (mul_le_mul' le_rfl
            (Finset.sum_le_sum fun l _ => lintegral_mono_set fun p hp =>
              ⟨hp.2.1, mem_image_of_mem _ hp.1⟩)))
        rintro ⟨t, _⟩ ⟨ht, z, hz, rfl⟩
        exact ⟨⟨(t, z), ⟨Ico_subset_Icc_self ht, hz⟩, rfl⟩, ht, mem_univ _⟩
    _ = _ := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine congrArg _ (Finset.sum_congr rfl fun l _ => Eq.trans (tsum_congr fun n =>
          lintegral_congr fun p => ?_) (tsum_lintegral_translate
            (hL.image continuous_snd).measurableSet _))
        rw [iteratedFDeriv_comp_add_fst]

end FurtherProofs.Orbifold.MetricBundle

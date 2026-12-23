/-
The volume along maps from a vector space to a manifold of the same dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxExistence

/-!
# The volume along immersed pieces

A smooth map from a normed space to a Riemannian manifold of the same dimension carries the measure
of a compact set on which its differential is injective to at most a multiple of the volume.
Conversely the volume on a compact part of a box is at most a multiple of the image of the measure.
If the source is a product with the line, as for an immersed solid torus, then the parameter of the
line through a point carries the volume to at most a multiple of the measure of the parameters.

## Main results

* `FurtherProofs.InstantonKnot.exists_map_restrict_le`: the image of a compact set.
* `FurtherProofs.InstantonKnot.Box.exists_restrict_image_le`: a compact part of a box.
* `FurtherProofs.InstantonKnot.Box.exists_parameter`: the parameter of the line.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]
  {T : MetricFrame I N n} {q : P → N}

namespace Box

/-- The volume of a part of the image of a box. -/
theorem volume_image (b : Box T q) [OpensMeasurableSpace P] [SFinite (volume : Measure P)]
    {s : Set N} (hs : MeasurableSet s) (hsb : s ⊆ b.map.target) :
    T.volume s = ∫⁻ p in q ⁻¹' s ∩ b.map.source, ENNReal.ofReal (b.density p) := by
  have h0 : MeasurableSet b.map.source := b.map.open_source.measurableSet
  have hm : AEMeasurable b.map ((volume.restrict b.map.source).withDensity fun p =>
      ENNReal.ofReal (b.density p)) :=
    (b.map.contMDiffOn.continuousOn.aemeasurable h0).mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : b.map ⁻¹' s ∩ b.map.source = q ⁻¹' s ∩ b.map.source := by
    ext p
    refine and_congr_left fun hp => ?_
    rw [mem_preimage, mem_preimage, b.eqOn hp]
  rw [← inter_eq_left.2 hsb, ← Measure.restrict_apply hs, ← b.map_withDensity,
    Measure.map_apply_of_aemeasurable hm hs, withDensity_apply', Measure.restrict_restrict' h0, h1,
    inter_eq_left.2 hsb]

/-- The volume on a compact part of the image of a box is at most a multiple of the image of the
measure of the source. -/
theorem exists_restrict_image_le (b : Box T q) [BorelSpace P] [SFinite (volume : Measure P)]
    [T2Space N] (hq : Continuous q) {K : Set P} (hK : IsCompact K) (hKb : K ⊆ b.map.source) :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      T.volume.restrict (q '' K) ≤ (C : ℝ≥0∞) • (volume.restrict K).map q := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (b.contDiffOn_density.continuousOn.mono hKb)
  refine ⟨max 1 C.toNNReal, le_max_left _ _, Measure.le_iff.2 fun s hs => ?_⟩
  have h1 : q ⁻¹' (s ∩ q '' K) ∩ b.map.source = q ⁻¹' s ∩ K := by
    ext p
    constructor
    · rintro ⟨⟨hp, p', hp', h⟩, hpb⟩
      rw [← b.eqOn hpb, ← b.eqOn (hKb hp')] at h
      exact ⟨hp, b.map.injOn (hKb hp') hpb h ▸ hp'⟩
    · exact fun hp => ⟨⟨hp.1, mem_image_of_mem q hp.2⟩, hKb hp.2⟩
  have hsub : s ∩ q '' K ⊆ b.map.target := by
    rintro _ ⟨-, p, hp, rfl⟩
    rw [← b.eqOn (hKb hp)]
    exact b.map.map_source (hKb hp)
  have hqK : MeasurableSet (q '' K) := (hK.image hq).measurableSet
  have hs' : MeasurableSet (q ⁻¹' s) := hq.measurable hs
  rw [Measure.restrict_apply hs, b.volume_image (hs.inter hqK) hsub, h1, Measure.smul_apply,
    Measure.map_apply hq.measurable hs, Measure.restrict_apply hs', smul_eq_mul]
  refine (setLIntegral_mono' (hs'.inter hK.measurableSet) fun p hp => ?_).trans
    (setLIntegral_const _ _).le
  refine (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC p hp.2))).trans ?_
  exact ENNReal.coe_le_coe.2 (le_max_right _ _)

end Box

/-- **The image of a compact set** on which the differential of a smooth map is injective: the
measure is carried to at most a multiple of the volume. -/
theorem exists_map_restrict_le [FiniteDimensional ℝ P] [BorelSpace P]
    [(volume : Measure P).IsAddHaarMeasure] [T2Space N] [BoundarylessManifold I N]
    (T : MetricFrame I N n) {q : P → N} (hq : ContMDiff 𝓘(ℝ, P) I ∞ q)
    (hd : finrank ℝ P = finrank ℝ E) {K : Set P} (hK : IsCompact K)
    (hKq : ∀ p ∈ K, Function.Injective (mfderiv 𝓘(ℝ, P) I q p)) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ (volume.restrict K).map q ≤ (C : ℝ≥0∞) • T.volume := by
  have hqm := hq.continuous.measurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (volume.restrict K).map q ≤ (C : ℝ≥0∞) • T.volume := by
    refine hK.induction_on (p := fun s => ∃ C : ℝ≥0,
      (volume.restrict s).map q ≤ (C : ℝ≥0∞) • T.volume) ?_ ?_ ?_ fun p hp => ?_
    · exact ⟨0, by simp⟩
    · rintro s t hst ⟨C, hC⟩
      exact ⟨C, (Measure.map_mono (Measure.restrict_mono hst le_rfl) hqm).trans hC⟩
    · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨C + C', (Measure.map_mono (Measure.restrict_union_le s t) hqm).trans ?_⟩
      rw [Measure.map_add _ _ hqm, ENNReal.coe_add, add_smul]
      exact add_le_add hC hC'
    · obtain ⟨b, hpb, -⟩ := exists_box T hq hd (hKq p hp) Filter.univ_mem
      have hρ := b.density_pos p hpb
      set ε := b.density p / 2
      have hε : 0 < ε := half_pos hρ
      have hU : IsOpen (b.map.source ∩ b.density ⁻¹' Ioi ε) :=
        b.contDiffOn_density.continuousOn.isOpen_inter_preimage b.map.open_source isOpen_Ioi
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ⟨hpb, half_lt_self hρ⟩), ε⁻¹.toNNReal,
        Measure.le_iff.2 fun s hs => ?_⟩
      have hs' : MeasurableSet (q ⁻¹' s) := hqm hs
      rw [Measure.map_apply hqm hs, Measure.restrict_apply hs', Measure.smul_apply, smul_eq_mul]
      have h1 : ENNReal.ofReal ε⁻¹ * ENNReal.ofReal ε = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hε.le), inv_mul_cancel₀ hε.ne', ENNReal.ofReal_one]
      rw [← one_mul (volume _), ← h1, mul_assoc]
      refine mul_le_mul_right ?_ _
      calc ENNReal.ofReal ε * volume (q ⁻¹' s ∩ (b.map.source ∩ b.density ⁻¹' Ioi ε))
          ≤ ∫⁻ p in q ⁻¹' s ∩ (b.map.source ∩ b.density ⁻¹' Ioi ε),
              ENNReal.ofReal (b.density p) := by
            rw [← setLIntegral_const]
            exact setLIntegral_mono' (hs'.inter hU.measurableSet) fun p hp =>
              ENNReal.ofReal_le_ofReal (le_of_lt hp.2.2)
        _ ≤ ∫⁻ p in q ⁻¹' (s ∩ b.map.target) ∩ b.map.source, ENNReal.ofReal (b.density p) := by
            refine lintegral_mono_set fun p hp => ⟨⟨hp.1, ?_⟩, hp.2.1⟩
            rw [← b.eqOn hp.2.1]
            exact b.map.map_source hp.2.1
        _ = T.volume (s ∩ b.map.target) :=
            (b.volume_image (hs.inter b.map.open_target.measurableSet) inter_subset_right).symm
        _ ≤ T.volume s := measure_mono inter_subset_left
  exact ⟨max 1 C, le_max_left _ _, hC.trans (by gcongr; exact le_max_right _ _)⟩

/-- **The parameter of the line** through a point of a part of a box whose source is a product with
the line: the volume is carried to at most a multiple of the measure of the parameters, if it is at
most a multiple of the image of the measure. -/
theorem Box.exists_parameter {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [SFinite (volume : Measure Y)] {q : ℝ × Y → N} (b : Box T q)
    (hq : Continuous q) {K : Set (ℝ × Y)} (hK : MeasurableSet K) (hKb : K ⊆ b.map.source)
    {a a' : ℝ} {D : Set Y} (hD : K ⊆ Icc a a' ×ˢ D) {C : ℝ≥0∞}
    (hle : T.volume.restrict (q '' K) ≤ C • (volume.restrict K).map q) :
    ∃ y : N → Y, Measurable y ∧ (∀ x ∈ q '' K, y x = (b.map.invFun x).2) ∧
      (T.volume.restrict (q '' K)).map y ≤ (C * ENNReal.ofReal (a' - a)) • volume.restrict D := by
  classical
  set y : N → Y := b.map.target.piecewise (fun x => (b.map.invFun x).2) 0
  have hy : Measurable y := (continuous_snd.comp_continuousOn
    b.map.contMDiffOn_invFun.continuousOn).measurable_piecewise continuousOn_const
      b.map.open_target.measurableSet
  have hinv (p : ℝ × Y) (hp : p ∈ K) : b.map.invFun (q p) = p := by
    rw [← b.eqOn (hKb hp)]
    exact b.map.left_inv (hKb hp)
  have hyq (p : ℝ × Y) (hp : p ∈ K) : y (q p) = p.2 := by
    have h2 : q p ∈ b.map.target := by
      rw [← b.eqOn (hKb hp)]
      exact b.map.map_source (hKb hp)
    exact (piecewise_eq_of_mem _ _ _ h2).trans (congrArg Prod.snd (hinv p hp))
  refine ⟨y, hy, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hyq p hp, hinv p hp]
  · have h2 : (volume.restrict K).map (y ∘ q) = (volume.restrict K).map Prod.snd :=
      Measure.map_congr ((ae_restrict_iff' hK).2 (ae_of_all _ hyq))
    calc (T.volume.restrict (q '' K)).map y
        ≤ (C • (volume.restrict K).map q).map y := Measure.map_mono hle hy
      _ = C • (volume.restrict K).map Prod.snd := by
          rw [Measure.map_smul, Measure.map_map hy hq.measurable, h2]
      _ ≤ C • (volume.restrict (Icc a a' ×ˢ D)).map Prod.snd := by
          gcongr
          exact measurable_snd
      _ = _ := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.map_snd_prod,
            Measure.restrict_apply_univ, Real.volume_Icc, smul_smul]

end FurtherProofs.InstantonKnot

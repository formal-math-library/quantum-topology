/-
The volume of an orbifold and that of the manifold over it, on compact sets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Volumes on compact sets

On compact sets the volume of an orbifold is bounded by that of the manifold over it and conversely.
So local estimates on the manifold are local estimates on the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.restrict_image_le`,
  `FurtherProofs.Orbifold.MetricFrame.exists_map_restrict_le`: the two bounds.
* `FurtherProofs.Orbifold.MetricFrame.exists_compact_pair`: compact sets over a given one and in a
  given neighbourhood.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  (T : MetricFrame I X n)

/-- The measure of a set of the manifold over a set of the orbifold. -/
private theorem map_restrict_apply {O : Set (Cover I X)} (hO : MeasurableSet O) {B : Set X}
    (hB : MeasurableSet B) : (T.cover.volume.restrict O).map proj B =
      ∫⁻ x in B, (O ∩ proj ⁻¹' {x}).encard ∂T.volume := by
  have hB' : MeasurableSet (proj ⁻¹' B : Set (Cover I X)) := continuous_proj.measurable hB
  rw [Measure.map_apply continuous_proj.measurable hB, Measure.restrict_apply hB',
    ← lintegral_indicator_one (hB'.inter hO),
    T.lintegral_cover (measurable_one.indicator (hB'.inter hO)), ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  rw [tsum_subtype (proj ⁻¹' {x}) ((proj ⁻¹' B ∩ O).indicator (1 : Cover I X → ℝ≥0∞)),
    indicator_indicator]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, ← ENNReal.tsum_set_one, ← tsum_subtype]
    refine congrArg (fun S : Set (Cover I X) => ∑' _ : S, (1 : ℝ≥0∞)) (Set.ext fun y => ?_)
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, (congrArg (· ∈ B) h.2).mpr hx, h.1⟩⟩
  · rw [indicator_of_notMem hx]
    exact ENNReal.tsum_eq_zero.2 fun y => indicator_of_notMem
      (fun h => hx ((congrArg (· ∈ B) h.1).mp h.2.1)) _

/-- Over an open set of the manifold the volume of its image is at most its own volume. -/
theorem restrict_image_le {O : Set (Cover I X)} (hO : IsOpen O) :
    T.volume.restrict (proj '' O) ≤ (T.cover.volume.restrict O).map proj := by
  have hO' : MeasurableSet (proj '' O : Set X) := (isOpenMap_proj _ hO).measurableSet
  refine Measure.le_iff.2 fun B hB => ?_
  rw [T.map_restrict_apply hO.measurableSet hB, Measure.restrict_apply hB, inter_comm,
    ← Measure.restrict_apply hO', ← lintegral_indicator_one hO']
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ proj '' O
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [indicator_of_mem (mem_image_of_mem _ hy), Pi.one_apply, ← ENat.toENNReal_one]
    exact ENat.toENNReal_le.2 (one_le_encard_iff_nonempty.2 ⟨y, hy, rfl⟩)
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- The volume of a compact set of the manifold is at most a multiple of that of its image. -/
theorem exists_map_restrict_le {L : Set (Cover I X)} (hL : IsCompact L) : ∃ C : ℝ≥0, 1 ≤ C ∧
    (T.cover.volume.restrict L).map proj ≤ (C : ℝ≥0∞) • T.volume.restrict (proj '' L) := by
  obtain ⟨m, hm⟩ := exists_encard_fiber_le hL
  refine ⟨1 + m, le_self_add, Measure.le_iff.2 fun B hB => ?_⟩
  rw [T.map_restrict_apply hL.measurableSet hB, Measure.smul_apply, Measure.restrict_apply hB,
    inter_comm, ← Measure.restrict_apply' hB, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul' le_rfl (lintegral_indicator_one_le _))
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ proj '' L
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    exact (ENat.toENNReal_le.2 (hm x)).trans (by simp)
  · have h : L ∩ proj ⁻¹' {x} = ∅ := eq_empty_of_forall_notMem fun y hy => hx ⟨y, hy.1, hy.2⟩
    simp [h]

/-- **Compact sets over a compact set**, and in a neighbourhood of it. -/
theorem exists_compact_pair {K K' : Set X} (hK : IsCompact K) (hKK : K ⊆ interior K') :
    ∃ L L' : Set (Cover I X), IsCompact L ∧ IsCompact L' ∧ L ⊆ interior L' ∧ MapsTo proj L' K' ∧
      K ⊆ proj '' L ∧ T.volume.restrict K ≤ (T.cover.volume.restrict L).map proj ∧ ∃ C : ℝ≥0,
        1 ≤ C ∧ (T.cover.volume.restrict L').map proj ≤ (C : ℝ≥0∞) • T.volume.restrict K' := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := Cover I X)
  obtain ⟨L, hL, hLK, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_interior hKK
  obtain ⟨L', hL', h1, h2⟩ := exists_compact_between hL
    (isOpen_interior.preimage continuous_proj) hLK
  have h3 : MapsTo proj L' K' := fun y hy => interior_subset (h2 hy)
  obtain ⟨C, hC1, hC⟩ := T.exists_map_restrict_le hL'
  refine ⟨L, L', hL, hL', h1, h3, hKL.trans (image_mono interior_subset), ?_, C, hC1, hC.trans ?_⟩
  · exact (Measure.restrict_mono hKL le_rfl).trans ((T.restrict_image_le isOpen_interior).trans
      (Measure.map_mono (Measure.restrict_mono interior_subset le_rfl) continuous_proj.measurable))
  · exact Measure.le_iff.2 fun B _ => mul_le_mul' le_rfl
      (Measure.restrict_mono h3.image_subset le_rfl B)

variable {T} {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {g : X → ε} {p : ℝ≥0∞} {K : Set X}
  {L : Set (Cover I X)}

/-- The norm on a set of the orbifold is bounded by the norm on a set over it. -/
theorem eLpNorm_le_eLpNorm_comp_proj
    (h : T.volume.restrict K ≤ (T.cover.volume.restrict L).map proj)
    (hg : AEStronglyMeasurable g T.volume) :
    eLpNorm g p (T.volume.restrict K) ≤ eLpNorm (g ∘ proj) p (T.cover.volume.restrict L) := by
  refine (eLpNorm_mono_measure g h).trans_eq
    (eLpNorm_map_measure (hg.mono_ac ?_) continuous_proj.measurable.aemeasurable)
  exact (Measure.restrict_le_self.absolutelyContinuous.map continuous_proj.measurable).trans
    T.quasiMeasurePreserving_proj.absolutelyContinuous

omit [I.Boundaryless]

variable {C : ℝ≥0} (hC : 1 ≤ C)
  (h : (T.cover.volume.restrict L).map proj ≤ (C : ℝ≥0∞) • T.volume.restrict K) (hp : 1 ≤ p)
include hC h hp

/-- The norm on a set of the manifold is bounded by the norm on a set under it. -/
theorem eLpNorm_comp_proj_le (hg : AEStronglyMeasurable g (T.volume.restrict K)) :
    eLpNorm (g ∘ proj) p (T.cover.volume.restrict L) ≤ C * eLpNorm g p (T.volume.restrict K) := by
  rw [← eLpNorm_map_measure (hg.mono_ac (Measure.absolutelyContinuous_of_le_smul h))
    continuous_proj.measurable.aemeasurable]
  refine (eLpNorm_mono_measure g h).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
  refine mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hC) ?_).trans_eq
    (ENNReal.rpow_one _)) le_rfl
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (by simpa using hp)).trans_eq ENNReal.toReal_one

/-- Functions in a Lebesgue space on a set are in it on a set over it. -/
theorem memLp_comp_proj (hg : MemLp g p (T.volume.restrict K)) :
    MemLp (g ∘ proj) p (T.cover.volume.restrict L) :=
  ⟨(hg.1.mono_ac (Measure.absolutelyContinuous_of_le_smul h)).comp_aemeasurable
    continuous_proj.measurable.aemeasurable, (eLpNorm_comp_proj_le hC h hp hg.1).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.2)⟩

end FurtherProofs.Orbifold.MetricFrame

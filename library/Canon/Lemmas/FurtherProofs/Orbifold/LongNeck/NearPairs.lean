/-
Connections on long necks near pairs of connections on the halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic

/-!
# Connections near pairs of connections on the halves

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isClose_trans`: the triangle inequality for
  transforms.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

namespace QuaternionBundle

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B C : M → FormSpace} {δ δ' : ℝ≥0∞}

/-- A transform of the second connection is close to the first. -/
theorem exists_isClose_symm (h : ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u A) B δ) :
    ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u B) A δ := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, hvA⟩ := IsGaugeEquivalent.symm (F := F) (A := A) ⟨u, hu, rfl⟩
  refine ⟨v, hv, h.symm.of_norm_eq fun x => ?_⟩
  conv_lhs => rw [← hvA]
  exact norm_gaugeTransform_sub_gaugeTransform (hv.2 x) _ _

/-- **The triangle inequality** for transforms. -/
theorem exists_isClose_trans [T2Space M]
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hC : F.IsConnection C)
    (h : ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u A) B δ)
    (h' : ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u B) C δ') :
    ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u A) C (δ + δ') := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  refine ⟨u * v, mul_mem hu hv, ?_⟩
  rw [gaugeTransform_mul hu hv, ← union_self univ]
  exact MetricFrame.IsClose.trans (h.of_norm_eq fun x =>
    norm_gaugeTransform_sub_gaugeTransform (hv.2 x) _ _) h'
    (((hA.gaugeTransform hu).gaugeTransform hv).1.sub
      (hB.gaugeTransform hv).1).stronglyMeasurable.aestronglyMeasurable
    ((hB.gaugeTransform hv).1.sub hC.1).stronglyMeasurable.aestronglyMeasurable

end QuaternionBundle

end FurtherProofs.Orbifold

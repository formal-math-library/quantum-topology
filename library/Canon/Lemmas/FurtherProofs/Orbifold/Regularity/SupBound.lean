/-
Sup bounds for sections over orbifolds by their covariant derivatives in square mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Sup bounds for sections

On a compact set in the interior of `K'` the covariant derivatives of a section up to the order `m`
are bounded by those up to the order `m` plus the dimension, in `L²` over `K'`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.eLpNorm_orderSize_le`,
  `FurtherProofs.Orbifold.MetricBundle.IsSmooth.eLpNorm_orderSize_comp_proj_le`: the norms of the
  covariant derivatives on the orbifold and on the manifold.
* `FurtherProofs.Orbifold.MetricBundle.exists_orderSize_le_eLpNorm`: sup bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : X → V} {m : ℕ} {K K' : Set X} {L : Set (Cover I X)} {p : ℝ≥0∞}

/-- The derivatives on a set of the orbifold are bounded by those on a set over it. -/
theorem IsSmooth.eLpNorm_orderSize_le (hf : F.IsSmooth f)
    (h : T.volume.restrict K ≤ (T.cover.volume.restrict L).map proj) :
    eLpNorm (F.orderSize m f) p (T.volume.restrict K) ≤
      eLpNorm (F.cover.orderSize m (f ∘ proj)) p (T.cover.volume.restrict L) :=
  (MetricFrame.eLpNorm_le_eLpNorm_comp_proj h
    (measurable_orderSize m hf).aestronglyMeasurable).trans_eq
      (congrArg (fun g : Cover I X → ℝ≥0∞ => eLpNorm g p _) (funext fun y => hf.orderSize_proj m y))

/-- The derivatives on a set of the manifold are bounded by those on a set under it. -/
theorem IsSmooth.eLpNorm_orderSize_comp_proj_le (hf : F.IsSmooth f) {C : ℝ≥0} (hC : 1 ≤ C)
    (h : (T.cover.volume.restrict L).map proj ≤ (C : ℝ≥0∞) • T.volume.restrict K) (hp : 1 ≤ p) :
    eLpNorm (F.cover.orderSize m (f ∘ proj)) p (T.cover.volume.restrict L) ≤
      C * eLpNorm (F.orderSize m f) p (T.volume.restrict K) :=
  (congrArg (fun g : Cover I X → ℝ≥0∞ => eLpNorm g p _)
    (funext fun y => (hf.orderSize_proj m y).symm)).trans_le
      (MetricFrame.eLpNorm_comp_proj_le hC h hp (measurable_orderSize m hf).aestronglyMeasurable)

/-- **Sup bounds** for sections with their covariant derivatives. -/
theorem exists_orderSize_le_eLpNorm (F : MetricBundle T V) (hK : IsCompact K)
    (hKK : K ⊆ interior K') (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F.orderSize m u x ≤
        C * eLpNorm (F.orderSize (m + finrank ℝ E) u) 2 (T.volume.restrict K') := by
  obtain ⟨L, L', hL, -, hLL, -, hKL, -, C, hC1, hC⟩ := T.exists_compact_pair hK hKK
  obtain ⟨D, hD⟩ := F.cover.exists_orderSize_le_eLpNorm hL hLL m
  refine ⟨D * C, fun u hu x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  rw [hu.orderSize_proj, ENNReal.coe_mul, mul_assoc]
  exact (hD _ hu y hy).trans
    (mul_le_mul' le_rfl (hu.eLpNorm_orderSize_comp_proj_le hC1 hC one_le_two))

end FurtherProofs.Orbifold.MetricBundle

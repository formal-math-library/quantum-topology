/-
Families of sections with bounds of all derivatives on compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound

/-!
# Bounds of all derivatives along a filter

A family of sections is bounded with all derivatives on compact sets, late along a filter, if an
operator of Dirac type does not need more derivatives than it gets: bounds of the derivatives up to
an order on all compact sets give bounds of the derivatives of the images up to this order.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_eventually_orderSize_le`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}

/-- **Bounds of all derivatives** along a filter. -/
theorem IsParallelSymbol.exists_eventually_orderSize_le (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) {ι : Type*} {l : Filter ι} {u : ι → M → V} (hu : ∀ i, F.IsSmooth (u i))
    (h0 : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (u i) 2 (T.volume.restrict K) ≤ C)
    (hD : ∀ m, (∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l,
      eLpNorm (F.orderSize m (u i)) 2 (T.volume.restrict K) ≤ C) → ∀ K, IsCompact K →
        ∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (F'.orderSize m fun x => ∑ k, γ k (F.deriv k (u i) x)) 2
          (T.volume.restrict K) ≤ C) (m : ℕ) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize m (u i) x ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have h1 (m : ℕ) : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l,
      eLpNorm (F.orderSize m (u i)) 2 (T.volume.restrict K) ≤ C := by
    induction m with
    | zero =>
      have h1 (i : ι) : F.orderSize 0 (u i) = fun x => ‖u i x‖ₑ := rfl
      simpa only [h1, eLpNorm_enorm] using h0
    | succ m ih =>
      intro K hK
      obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
      obtain ⟨B, hB⟩ := ih K' hK'
      obtain ⟨B', hB'⟩ := hD m ih K' hK'
      obtain ⟨C, hC⟩ := h.exists_eLpNorm_orderSize_succ_le hγ hK hK' hKK m
      refine ⟨C * (B + B'), ?_⟩
      filter_upwards [hB, hB'] with i h1 h2
      refine (hC (u i) (hu i)).trans ?_
      push_cast
      gcongr
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨B, hB⟩ := h1 (m + finrank ℝ E) K' hK'
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_eLpNorm hK hKK m
  refine ⟨C * B, hB.mono fun i hi x hx => (hC (u i) (hu i) x hx).trans ?_⟩
  push_cast
  gcongr

end FurtherProofs.InstantonKnot

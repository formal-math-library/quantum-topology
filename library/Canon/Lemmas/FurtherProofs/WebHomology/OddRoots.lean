/-
Square roots across an edge of a web in the charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.RoughBifold.Official

/-!
# Square roots across an edge

In a bifold atlas of a web the stabilisers on the edges have order two, so a complex coordinate
across an edge has a square root in the charts, and the half turn of the chart changes the sign of
this root.  The charts need not be smooth along the edge.

## Main result

* `FurtherProofs.WebHomology.exists_isOddRoot`
-/

open scoped Manifold ContDiff Topology
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {K V : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M K} {i : A.Index} {x : Coord 3}

/-- The stabilisers on the edges of a web have order two. -/
theorem card_filter_axes (hK : IsWeb K V) (hx : x ∈ A.domain i) (hp : A.chart i x ∈ K \ V) :
    {k ∈ A.axes i | x k = 0}.card = 2 := by
  obtain ⟨J, hJ, hJx, -⟩ := RoughBifold.exists_quotient_edge hK hx hp
  rw [← hJ]
  exact congrArg Finset.card (Finset.ext fun k => Finset.mem_filter.trans (hJx k).symm)

/-- **Complex coordinates across an edge** have odd square roots. -/
theorem exists_isOddRoot (hK : IsWeb K V) (hx : x ∈ A.domain i) (hp : A.chart i x ∈ K \ V)
    {ψ : M → ℂ} (hψ : ∀ᶠ m in 𝓝 (A.chart i x), ContinuousAt ψ m)
    (h0 : ∀ᶠ m in 𝓝 (A.chart i x), m ∈ K ↔ ψ m = 0) {c : ℂ → M} (hc0 : c 0 = A.chart i x)
    (hc : ∀ᶠ z in 𝓝 0, ContinuousAt c z ∧ ψ (c z) = z) :
    ∃ s r, Orbifold.Official.IsOddRoot A ψ i x s r :=
  Supplements.StrongMarking.exists_isOddRoot hx (card_filter_axes hK hx hp) hψ h0 hc0 hc

end FurtherProofs.WebHomology

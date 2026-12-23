/-
Flat charts at the points with disc neighbourhoods.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Models

/-!
# Disc charts

At a point with a disc neighbourhood the chart of a flat simple polyhedron shows it as the plane
of the first two coordinates.

## Main results

* `HandleCalculus.LineField.exists_discChart`: the chart.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineModel

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W X : Set E} {x : E}

/-- At a disc point the flat chart shows the polyhedron as a plane. -/
theorem exists_discChart (hX : IsFlatSimpleSubpolyhedron X W) (hx : x ∈ discPoints X) :
    ∃ g : (Fin 4 → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = x ∧
      g '' Icc (-1) 1 ⊆ W ∧ g '' Icc (-1) 1 ∈ 𝓝[W] x ∧
      ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ q 2 = 0 ∧ q 3 = 0 := by
  obtain ⟨g, m, hm, hg, hg0, hgW, hgn, hgX⟩ := hX.2 x hx.1
  have hXW : X ⊆ W := fun y hy ↦ by
    obtain ⟨h, -, -, -, hh0, hhW, -, -⟩ := hX.2 y hy
    exact hh0 ▸ hhW (mem_image_of_mem h (by simp))
  have hmodels : m ∈ Shadow.shadowModels := by
    rcases hm with rfl | rfl | rfl <;> simp [Shadow.shadowModels]
  obtain ⟨hmp, hmc⟩ := Shadow.isCompactPolyhedron_models hmodels
  have hkind := kind_of_chart hg hg0 hgn hgX hXW hmp hmc
  obtain rfl : m = disc := by
    rcases hm with h | h | h
    · exact h
    · exact absurd (h ▸ hkind) (not_kind_singular_of_kind_disc hx.1 hx.2).1
    · exact absurd (h ▸ hkind) (not_kind_singular_of_kind_disc hx.1 hx.2).2
  refine ⟨g, hg, hg0, hgW, hgn, fun q hq ↦ (hgX q hq).trans ?_⟩
  have habs : ∀ i, |q i| ≤ 1 := fun i ↦ abs_le.2 ⟨hq.1 i, hq.2 i⟩
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, habs 0, habs 1⟩, h.2⟩⟩

end HandleCalculus.LineField

end

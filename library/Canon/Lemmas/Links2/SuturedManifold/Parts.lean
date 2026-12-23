import Canon.Lemmas.Links2.SuturedManifold.Collar
import Canon.Published2.SuturedManifold.Parts

/-!
# The closed parts of the boundary of a sutured manifold

The positive and the negative part lie in the boundary and have exactly the sutures in common.

## Main statements

* `Published2.SuturedManifold.positivePart_inter_negativePart`
* `Published2.SuturedManifold.positivePart_subset_boundary`
* `Published2.SuturedManifold.negativePart_subset_boundary`
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

theorem collar_mem_positivePart_iff (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ positivePart γ ↔ 0 ≤ p.2 := by
  rw [positivePart, collar_mem_rPlus_union_iff, mem_Icc]
  exact ⟨fun h => h.elim zero_le_one.trans And.left,
    fun h => (le_total 1 p.2).imp id fun h' => ⟨h, h'⟩⟩

theorem collar_mem_negativePart_iff (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ negativePart γ ↔ p.2 ≤ 0 := by
  rw [negativePart, collar_mem_rMinus_union_iff, mem_Icc]
  exact ⟨fun h => h.elim (fun h => h.trans (by norm_num)) And.right,
    fun h => (le_total p.2 (-1)).imp id fun h' => ⟨h', h⟩⟩

theorem mem_sutures_iff {x : M} : x ∈ sutures γ ↔ ∃ i z, γ.collar i (z, 0) = x := by
  simp only [sutures, mem_iUnion, mem_range, Sutured.SuturedManifold.suture]

theorem positivePart_subset_boundary : positivePart γ ⊆ (𝓡∂ 3).boundary M := by
  rintro x (h | h)
  · rw [γ.boundary_eq]
    exact .inl (.inl (.inl h))
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
    exact γ.collar_subset i (mem_range_self p)

theorem negativePart_subset_boundary : negativePart γ ⊆ (𝓡∂ 3).boundary M := by
  rintro x (h | h)
  · rw [γ.boundary_eq]
    exact .inl (.inl (.inr h))
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
    exact γ.collar_subset i (mem_range_self p)

theorem positivePart_inter_negativePart : positivePart γ ∩ negativePart γ = sutures γ := by
  ext x
  rw [mem_sutures_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hcollar : ∃ i p, γ.collar i p = x := by
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact (γ.disjoint_rPlus_rMinus.le_bot ⟨h1, h2⟩).elim
        · obtain ⟨i, p, -, h⟩ := mem_iUnion.1 h2
          exact ⟨i, p, h⟩
      · obtain ⟨i, p, -, h⟩ := mem_iUnion.1 h1
        exact ⟨i, p, h⟩
    obtain ⟨i, p, rfl⟩ := hcollar
    rw [collar_mem_positivePart_iff] at h1
    rw [collar_mem_negativePart_iff] at h2
    exact ⟨i, p.1, by rw [← le_antisymm h2 h1]⟩
  · rintro ⟨i, z, rfl⟩
    exact ⟨(collar_mem_positivePart_iff γ i _).2 le_rfl,
      (collar_mem_negativePart_iff γ i _).2 le_rfl⟩

end Published2.SuturedManifold

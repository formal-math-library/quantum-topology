/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopManifold.Basic

/-!
# Complements of the interiors of closed sets in a compact manifold

If the complement of the interior of a closed set has half-space charts at the points of the set,
it is a manifold with boundary.  Its boundary points are those of the set and the boundary points
of the manifold.

## Main results

* `FurtherTheorems.GraphHQFT.isTopologicalManifold_compl_interior`
* `FurtherTheorems.GraphHQFT.mem_boundary_compl_interior`
-/

open Set Topology TopManifold

namespace FurtherTheorems.GraphHQFT

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The complement of a closed set is open in the complement of its interior. -/
theorem isOpenEmbedding_compl_inclusion (hA : IsClosed A) :
    IsOpenEmbedding (inclusion (compl_subset_compl.2 (interior_subset : interior A ⊆ A))) :=
  .of_continuous_injective_isOpenMap (continuous_inclusion _) (inclusion_injective _)
    (hA.isOpen_compl.isOpenMap_inclusion _)

/-- Outside a closed set the complement of its interior has the boundary of the space. -/
theorem mem_boundary_compl_interior_of_notMem (hA : IsClosed A) {x : ↥(interior A)ᶜ}
    (hx : (x : X) ∉ A) : x ∈ boundary n ↥(interior A)ᶜ ↔ (x : X) ∈ boundary n X :=
  (mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_compl_inclusion hA) ⟨x, hx⟩).trans
    (mem_boundary_iff_of_isOpenEmbedding hA.isOpen_compl.isOpenEmbedding_subtypeVal ⟨x, hx⟩).symm

/-- **The boundary of the complement of the interior** of a closed set with half-space charts at its
points. -/
theorem mem_boundary_compl_interior (hA : IsClosed A)
    (h : ∀ x : ↥(interior A)ᶜ, (x : X) ∈ A → x ∈ boundary n ↥(interior A)ᶜ)
    {x : ↥(interior A)ᶜ} :
    x ∈ boundary n ↥(interior A)ᶜ ↔ (x : X) ∈ A ∨ (x : X) ∈ boundary n X := by
  by_cases hx : (x : X) ∈ A
  · exact iff_of_true (h x hx) (Or.inl hx)
  · rw [mem_boundary_compl_interior_of_notMem hA hx, or_iff_right hx]

/-- **The complement of the interior of a closed set is a manifold with boundary** if it has
half-space charts at the points of the set. -/
theorem isTopologicalManifold_compl_interior (hX : IsTopologicalManifold n X) (hA : IsClosed A)
    (h : ∀ x : ↥(interior A)ᶜ, (x : X) ∈ A → x ∈ boundary n ↥(interior A)ᶜ) :
    IsTopologicalManifold n ↥(interior A)ᶜ := by
  have := hX.secondCountableTopology
  have := hX.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun x => ?_
  by_cases hx : (x : X) ∈ A
  · obtain ⟨Φ, hΦ, -⟩ := h x hx
    exact ⟨Φ, hΦ⟩
  · obtain ⟨Φ, hΦ⟩ := (hX.of_isOpen hA.isOpen_compl).exists_halfSpace_chart ⟨x, hx⟩
    have hj := isOpenEmbedding_compl_inclusion hA
    have : Nonempty ↥Aᶜ := ⟨⟨x, hx⟩⟩
    refine ⟨(hj.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    have e : (hj.toOpenPartialHomeomorph _).symm x = ⟨x, hx⟩ :=
      hj.toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e]
    exact ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, hΦ⟩

end FurtherTheorems.GraphHQFT

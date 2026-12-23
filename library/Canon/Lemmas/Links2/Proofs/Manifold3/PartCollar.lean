import Canon.Lemmas.Links2.Proofs.Manifold3.CornerCollar
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.FlatSide

/-!
# A collar of a part of the boundary

A part of the boundary of a compact 3-manifold has a flat frontier if it looks like a half plane at
every point of its frontier. Such a part has a collar in the manifold, an open product neighbourhood
with the part as one end.

## Main results

* `Published2.Links.Manifold3.exists_part_collar`
-/

open Set Topology TopManifold

namespace Published2.Links.Manifold3

/-- A part of the boundary of a compact 3-manifold with flat frontier has a collar in the
manifold. -/
theorem exists_part_collar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) {P : Set (boundary 3 X)} (hP : IsClosed P)
    (h : ∀ x ∈ frontier P, IsFlatSideAt 1 P x) :
    ∃ H : P × Ico (0 : ℝ) (1 / 4) → X, IsOpenEmbedding H ∧
      ∀ s : P, H (s, ⟨0, by norm_num⟩) = s.1 := by
  have := hX.1
  have : T2Space X := hX.2.1
  have hB : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart hX.exists_halfSpace_chart
  have hN : ∀ x : boundary 3 X, ∃ φ : OpenPartialHomeomorph (boundary 3 X)
      (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source := exists_chart_boundary
  have hfr : frontier (closure Pᶜ) = frontier P := by
    refine (frontier_closure_subset.trans (frontier_compl P).subset).antisymm fun x hx ↦ ?_
    exact (h x hx).closure_compl.mem_frontier
  have hR : ∀ x ∈ frontier (closure Pᶜ), IsFlatSideAt 1 (closure Pᶜ) x := fun x hx ↦
    (h x (hfr ▸ hx)).closure_compl
  let e : ∀ A : Set (boundary 3 X), A ≃ₜ ↥(Subtype.val '' A : Set X) := fun A ↦
    IsEmbedding.subtypeVal.homeomorphImage A
  have key : ∀ A C : Set (boundary 3 X), (∀ x ∈ frontier A, IsFlatSideAt 1 A x) →
      (∀ x ∈ A, x ∈ frontier A ↔ x ∈ C) → ∀ x : ↥(Subtype.val '' A : Set X),
        x ∈ boundary 2 ↥(Subtype.val '' A : Set X) ↔
          x ∈ {G : ↥(Subtype.val '' A : Set X) | G.1 ∈ (Subtype.val '' C : Set X)} := by
    intro A C hA hAC x
    obtain ⟨y, rfl⟩ := (e A).surjective x
    rw [← mem_preimage, preimage_boundary, boundary_of_flatSide hN hA]
    refine (hAC _ y.2).trans ?_
    exact (Subtype.val_injective.mem_set_image (s := C)).symm
  have hXb : ∀ x, x ∈ boundary 3 X ↔
      x ∈ (Subtype.val '' P ∪ Subtype.val '' closure Pᶜ : Set X) := fun x ↦ by
    refine ⟨fun hx ↦ ?_, by rintro (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact y.2⟩
    by_cases hxP : (⟨x, hx⟩ : boundary 3 X) ∈ P
    · exact Or.inl ⟨_, hxP, rfl⟩
    · exact Or.inr ⟨_, subset_closure hxP, rfl⟩
  obtain ⟨H, hH, hH0⟩ := exists_corner_collar hX hXb
    (hB.isClosedEmbedding_subtypeVal.isClosedMap _ hP)
    (hB.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
    ((isTopologicalManifold_of_flatSide hN h).of_homeomorph (e P))
    (key P _ h fun x hx ↦ by
      rw [frontier_eq_closure_inter_closure, hP.closure_eq]
      exact and_iff_right hx)
    ((isTopologicalManifold_of_flatSide hN hR).of_homeomorph (e _))
    (key _ P hR fun x hx ↦ by
      rw [hfr, frontier_eq_closure_inter_closure, hP.closure_eq]
      exact and_iff_left hx)
  exact ⟨H ∘ (e P).prodCongr (Homeomorph.refl _), hH.comp (Homeomorph.isOpenEmbedding _),
    fun s ↦ hH0 _⟩

end Published2.Links.Manifold3

import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves
import Canon.SimplicialComplex.Stellar

/-!
# Starring a list of facets is stellar subdivision

The proofs write a finite simplicial complex on natural numbers as the list of its facets, each
facet as the number whose binary digits are its vertices.  `complexOf L` is the complex with these
facets, as a set of finite sets.  Starring the list at a new vertex gives the facets of the stellar
subdivision of the complex, whatever the face and the vertex are.

## Main results

* `complexOf_star`: the complex of the starred list is the stellar subdivision.
* `complexOf_kernelStar`: the same for the version that the kernel evaluates.
-/

open Canon.FacetComplex

namespace Published2.Links.FacetComplex

/-- The simplicial complex whose faces are the nonempty sets of vertices of the facets in `L`; the
vertices of a facet are the positions of its binary digits one. -/
def complexOf (L : List ℕ) : PreAbstractSimplicialComplex ℕ where
  faces := {s | s.Nonempty ∧ ∃ t ∈ L, ∀ i ∈ s, t.testBit i}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, h⟩ =>
    ⟨hs, fun _ hr hne => ⟨hne, t, ht, fun i hi => h i (hr hi)⟩⟩

/-- The faces of the complex of a list of facets. -/
theorem mem_complexOf {L : List ℕ} {s : Finset ℕ} :
    s ∈ (complexOf L).faces ↔ s.Nonempty ∧ ∃ t ∈ L, ∀ i ∈ s, t.testBit i :=
  Iff.rfl

/-- Starring the face with the vertices `σ` at the vertex `w` in a list of facets gives the facets
of the stellar subdivision of the complex on that face with new vertex `w`, for all `w`, `σ` and all
lists. -/
theorem complexOf_star (w : ℕ) (σ L : List ℕ) :
    complexOf (star w σ L) = (complexOf L).stellarSubdivisionB σ.toFinset w := by
  have hbit : ∀ t i j : ℕ, t.testBit i →
      (((t ^^^ 2 ^ i) ||| 2 ^ w).testBit j ↔ j = w ∨ t.testBit j ∧ j ≠ i) := by
    intro t i j hi
    rw [Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hj : j = i
    · subst hj
      simp [hi, @eq_comm _ w]
    · simp [hj, Ne.symm hj, @eq_comm _ w, or_comm]
  ext s
  change s.Nonempty ∧ _ ↔ (s.Nonempty ∧ _) ∧ _ ∨ w ∈ s ∧ _ ∧ Finset.Nonempty _ ∧ _
  constructor
  · rintro ⟨hs, u, hu, h⟩
    obtain ⟨t, ht, ⟨hσ, i, hi, rfl⟩ | ⟨hσ, rfl⟩⟩ := mem_star.1 hu
    · have h' := fun j hj => (hbit t i j (hσ i hi)).1 (h j hj)
      by_cases hw : w ∈ s
      · refine Or.inr ⟨hw, fun hsub => ?_, ⟨i, by simp [hi]⟩, t, ht, fun j hj => ?_⟩
        · have := Finset.mem_erase.1 (hsub (List.mem_toFinset.2 hi))
          exact (h' i this.2).elim this.1 fun h => h.2 rfl
        · rcases Finset.mem_union.1 hj with hj | hj
          · exact ((h' j (Finset.mem_of_mem_erase hj)).resolve_left (Finset.ne_of_mem_erase hj)).1
          · exact hσ j (List.mem_toFinset.1 hj)
      · have h'' := fun j hj => (h' j hj).resolve_left fun e => hw (e ▸ hj)
        exact Or.inl ⟨⟨hs, t, ht, fun j hj => (h'' j hj).1⟩,
          fun hsub => (h'' i (hsub (List.mem_toFinset.2 hi))).2 rfl⟩
    · exact Or.inl ⟨⟨hs, u, ht, h⟩, fun hsub => hσ fun j hj => h j (hsub (List.mem_toFinset.2 hj))⟩
  · rintro (⟨⟨hs, t, ht, h⟩, hsub⟩ | ⟨hw, hsub, -, t, ht, h⟩)
    · refine ⟨hs, ?_⟩
      obtain ⟨i, hi, his⟩ := Finset.not_subset.1 hsub
      by_cases hσ : ∀ j ∈ σ, t.testBit j
      · refine ⟨_, mem_star.2 ⟨t, ht, Or.inl ⟨hσ, i, List.mem_toFinset.1 hi, rfl⟩⟩, fun j hj => ?_⟩
        exact (hbit t i j (hσ i (List.mem_toFinset.1 hi))).2
          (Or.inr ⟨h j hj, fun e => his (e ▸ hj)⟩)
      · exact ⟨t, mem_star.2 ⟨t, ht, Or.inr ⟨hσ, rfl⟩⟩, h⟩
    · obtain ⟨i, hi, his⟩ := Finset.not_subset.1 hsub
      have hσ : ∀ j ∈ σ, t.testBit j := fun j hj =>
        h j (Finset.mem_union_right _ (List.mem_toFinset.2 hj))
      refine ⟨⟨w, hw⟩, _, mem_star.2 ⟨t, ht, Or.inl ⟨hσ, i, List.mem_toFinset.1 hi, rfl⟩⟩,
        fun j hj => (hbit t i j (hσ i (List.mem_toFinset.1 hi))).2 ?_⟩
      by_cases hjw : j = w
      · exact Or.inl hjw
      · have hj' := Finset.mem_erase.2 ⟨hjw, hj⟩
        exact Or.inr ⟨h j (Finset.mem_union_left _ hj'), fun e => his (e ▸ hj')⟩

/-- Starring by the version of the kernel is stellar subdivision of the complex, for all faces,
vertices and lists of facets. -/
theorem complexOf_kernelStar (w : ℕ) (σ L : List ℕ) :
    complexOf (Kernel.star w σ L) = (complexOf L).stellarSubdivisionB σ.toFinset w := by
  rw [Kernel.star_eq, complexOf_star]

end Published2.Links.FacetComplex

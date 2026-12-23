/-
Elementary moves of oriented families of 4-simplices are bistellar moves of their complexes.
-/
import Canon.Lemmas.Links2.Proofs.CraneYetter.FacetSupports
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm

/-!
# Moves of oriented families of 4-simplices and bistellar moves

The proofs work with families of oriented 4-simplices, given as quintuples of vertices, and with
elementary moves `CraneYetter.Bridge.Facets.move` of such families.  The official notion is the
bistellar move `PreAbstractSimplicialComplex.IsBistellarMoveOfDim` of simplicial complexes.  The
moves of a closed oriented family are exactly the bistellar moves of dimension four of its complex.

## Main results

* `Published2.Links.FacetMove.facetComplex_move`: the complex of the moved family is the bistellar
  flip of the complex.
* `Published2.Links.FacetMove.isBistellarMoveOfDim_iff_exists_move`: the two notions of a move
  agree.
-/

open Finset CraneYetter.Bridge CraneYetter.Bridge.Facets Published2.Links.FacetSides

namespace Published2.Links.FacetMove

variable {V : Type*} [DecidableEq V] {P : Finset (Fin 5 → V)} {w : Fin 6 → V} {S : Finset (Fin 6)}

/-- The simplices of the family that an exchange removes are those through the vertices at `S`. -/
theorem mem_side_iff_subset {Q : Finset (Fin 5 → V)} {σ σ' : Fin 6 → ℤˣ}
    (h : Exchange P Q w S σ σ') {t : Fin 5 → V} (ht : t ∈ P) :
    t ∈ side w Sᶜ σ ↔ S.image w ⊆ univ.image t := by
  refine ⟨fun ho => ?_, fun hs => h.mem_left t ht fun i hi => ?_⟩
  · obtain ⟨f, hf, -, rfl⟩ := (mem_side_iff _ _ _).1 ho
    rw [image_comp_succ h.injective]
    refine subset_erase.2 ⟨image_subset_image (subset_univ _), fun hx => ?_⟩
    obtain ⟨j, hj, hji⟩ := mem_image.1 hx
    exact mem_compl.1 hf (h.injective hji ▸ hj)
  · simpa using hs (mem_image_of_mem w hi)

/-- The complex of the family after a move is the bistellar flip of the complex of the family. -/
theorem facetComplex_move (h : CanMove P w S) :
    facetComplex (move P w S) = (facetComplex P).bistellarFlip (S.image w) (Sᶜ.image w) := by
  have hA : ∀ t ∈ P, t ∈ oldSide w S ↔ S.image w ⊆ univ.image t := fun t ht =>
    mem_side_iff_subset h.exchange ht
  have hmiss : ∀ s : Finset V, s ⊆ univ.image w → ¬ S.image w ⊆ s →
      ∃ t ∈ newSide w S, s ⊆ univ.image t := fun s hs hn => by
    obtain ⟨x, hx, hxs⟩ := not_subset.1 hn
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨f, rfl, -, hf⟩ := exists_perm_zero_one hj.symm 1
    exact ⟨_, mem_newSide_iff.2 ⟨f, hi, hf, rfl⟩,
      image_comp_succ h.injective f ▸ subset_erase.2 ⟨hs, hxs⟩⟩
  refine SetLike.coe_injective (Set.ext fun s => ?_)
  change s ∈ (facetComplex (move P w S)).faces ↔ (s ∈ (facetComplex P).faces ∧ ¬ S.image w ⊆ s) ∨
    (s.Nonempty ∧ s ⊆ S.image w ∪ Sᶜ.image w ∧ ¬ S.image w ⊆ s)
  rw [image_union_image_compl, mem_facetComplex, mem_facetComplex]
  constructor
  · rintro ⟨hne, t, ht, hst⟩
    rcases mem_union.1 ht with ht | ht
    · obtain ⟨htP, hto⟩ := mem_sdiff.1 ht
      exact Or.inl ⟨⟨hne, t, htP, hst⟩, fun hs => hto ((hA t htP).2 (hs.trans hst))⟩
    · obtain ⟨f, hf, -, rfl⟩ := mem_newSide_iff.1 ht
      rw [image_comp_succ h.injective] at hst
      exact Or.inr ⟨hne, hst.trans (erase_subset _ _), fun hs =>
        notMem_erase _ _ (hst (hs (mem_image_of_mem w hf)))⟩
  · rintro (⟨⟨hne, t, ht, hst⟩, hn⟩ | ⟨hne, hs, hn⟩)
    · by_cases hto : t ∈ oldSide w S
      · obtain ⟨f, -, -, rfl⟩ := mem_oldSide_iff.1 hto
        rw [image_comp_succ h.injective] at hst
        obtain ⟨t', ht', hst'⟩ := hmiss s (hst.trans (erase_subset _ _)) hn
        exact ⟨hne, t', mem_union_right _ ht', hst'⟩
      · exact ⟨hne, t, mem_union_left _ (mem_sdiff.2 ⟨ht, hto⟩), hst⟩
    · obtain ⟨t, ht, hst⟩ := hmiss s hs hn
      exact ⟨hne, t, mem_union_right _ ht, hst⟩

/-- The two notions of a move agree: a complex arises from the complex of a closed oriented family
of 4-simplices by one bistellar move of dimension four exactly when it is the complex of the family
that some applicable elementary move makes of the given one. -/
theorem isBistellarMoveOfDim_iff_exists_move (hP : IsClosed P)
    {L : PreAbstractSimplicialComplex V} :
    (facetComplex P).IsBistellarMoveOfDim 4 L ↔
      ∃ (w : Fin 6 → V) (S : Finset (Fin 6)), CanMove P w S ∧ L = facetComplex (move P w S) := by
  rw [PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff]
  constructor
  · rintro ⟨A, B, hAB, hc, rfl⟩
    obtain ⟨w, S, h, rfl, rfl⟩ := (supports_iff_exists_canMove hP).1 ⟨hAB, hc⟩
    exact ⟨w, S, h, (facetComplex_move h).symm⟩
  · rintro ⟨w, S, h, rfl⟩
    exact ⟨_, _, (supports_of_canMove h).1, (supports_of_canMove h).2, facetComplex_move h⟩

end Published2.Links.FacetMove

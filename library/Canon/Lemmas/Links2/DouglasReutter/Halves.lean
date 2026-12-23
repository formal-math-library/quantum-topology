import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Lemmas.Links2.DouglasReutter.BoundaryPair

/-!
# The two halves of the boundary of the 5-simplex

Some of the facets of the 5-simplex form a complex of dimension four; its boundary lies in the
complex of the other facets, and at most two 4-simplices lie on a tetrahedron.
-/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex

namespace Published2.DouglasReutter

/-- The facets opposite to the vertices in `A` form a finite complex, whose boundary lies in the
facets opposite to the other vertices, and at most two 4-simplices lie on a tetrahedron. -/
theorem isBoundaryPair_omittingFaces (A : Finset (Fin 6)) {L : PreAbstractSimplicialComplex (Fin 6)}
    (hL : L = omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ) :
    IsBoundaryPair (omittingFaces Finset.univ A) L := by
  subst hL
  refine ⟨Set.toFinite _, inf_le_left, fun s hs => ?_, fun t _ ht => ?_⟩
  · obtain ⟨hsn, t, ht, hst, htc, hu⟩ := hs
    obtain ⟨u, ⟨hu, htu, huc⟩, huniq⟩ := hu
    obtain ⟨-, -, i, hi, hit⟩ := id hu
    obtain ⟨j, hj⟩ : ∃ j, tᶜ = {i, j} ∧ i ≠ j := by
      have hc : tᶜ.card = 2 := by rw [Finset.card_compl, htc]; rfl
      have hi' : i ∈ tᶜ := Finset.mem_compl.2 fun h => hit (htu h)
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · exact ⟨b, he, hab⟩
      · exact ⟨a, by rw [he, Finset.pair_comm], hab.symm⟩
    refine ⟨⟨hsn, Finset.subset_univ _, i, hi, fun h => hit (htu (hst h))⟩, hsn,
      Finset.subset_univ _, j, Finset.mem_compl.2 fun hjA => hj.2 ?_, fun h => ?_⟩
    · have h1 : ∀ l ∈ A, l ∉ t → Finset.univ.erase l = u := fun l hl hlt =>
        huniq _ ⟨⟨⟨l + 1, Finset.mem_erase.2 ⟨by simp, Finset.mem_univ _⟩⟩,
          Finset.subset_univ _, l, hl, Finset.notMem_erase l _⟩,
          fun x hx => Finset.mem_erase.2 ⟨fun h => hlt (h ▸ hx), Finset.mem_univ x⟩,
          by rw [Finset.card_erase_of_mem (Finset.mem_univ l)]; rfl⟩
      have hjt : j ∉ t := Finset.mem_compl.1 (hj.1 ▸ by simp)
      have hit' : i ∉ t := Finset.mem_compl.1 (hj.1 ▸ by simp)
      by_contra hij
      have := (h1 i hi hit').trans (h1 j hjA hjt).symm
      exact Finset.notMem_erase i Finset.univ (this ▸ Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
    · exact Finset.mem_compl.1 (hj.1 ▸ by simp) (hst h)
  · have hsub : {u | u ∈ (omittingFaces Finset.univ A).faces ∧ t ⊆ u ∧ u.card = 5} ⊆
        (tᶜ.image fun i => Finset.univ.erase i : Finset (Finset (Fin 6))) := by
      rintro u ⟨-, htu, huc⟩
      have hc : uᶜ.card = 1 := by rw [Finset.card_compl, huc]; rfl
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_compl.2 fun h =>
        Finset.mem_compl.1 (hi ▸ Finset.mem_singleton_self i) (htu h), ?_⟩)
      rw [← compl_compl u, hi]
      ext x
      simp
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_compl, ht]
    rfl

end Published2.DouglasReutter

/-
The stellar subdivision of a numbered complex at a maximal face.
-/
import Canon.Lemmas.Triangulation.StellarSubdivision
import Canon.SimplicialComplex.Stellar

/-!
# The two stellar subdivisions

For a complex `K` on the vertices `0, …, N - 1` and a face `f` of `K`, the complex
`AbstractSimplicialComplex.stellar K f` has the new vertex `N`, joined to the proper subsets of `f`
alone. The stellar subdivision `PreAbstractSimplicialComplex.stellarSubdivisionB` of `K` on `f` with
the new vertex `N` has the cone over the boundary of the whole star of `f`.

## Main results

* `mem_stellarSubdivisionB`: the faces of the second complex.
* `stellar_eq_iff`: the two complexes are equal exactly when `f` is a maximal face of `K`, the case
  in which the first one is used.
-/

open Finset

namespace Published2.Links.Stellar

variable {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (f : Finset (Fin N))

/-- A set of vertices spans a face of the renumbered complex exactly when it spans a face of `K`. -/
theorem map_mem_map_faces (t : Finset (Fin N)) :
    t.map Fin.castSuccEmb ∈ (K.toPreAbstractSimplicialComplex.map Fin.castSucc).faces ↔
      t ∈ K.faces := by
  rw [map_eq_image]
  exact (image_injective (Fin.castSucc_injective N)).mem_set_image

/-- The faces of the stellar subdivision on `f`: those of `K` that do not contain `f`, and the sets
made of the new vertex and a set that does not contain `f` and lies with `f` in a face of `K`. -/
theorem mem_stellarSubdivisionB {s : Finset (Fin (N + 1))} :
    s ∈ ((K.toPreAbstractSimplicialComplex.map Fin.castSucc).stellarSubdivisionB
        (f.map Fin.castSuccEmb) (Fin.last N)).faces ↔
      (∃ t ∈ K.faces, ¬ f ⊆ t ∧ s = t.map Fin.castSuccEmb) ∨
        ∃ t : Finset (Fin N), ¬ f ⊆ t ∧ t ∪ f ∈ K.faces ∧
          s = insert (Fin.last N) (t.map Fin.castSuccEmb) := by
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, fun hft => h ((map_subset_map.2 hft).trans (map_eq_image _ _).subset),
      (map_eq_image Fin.castSuccEmb t).symm⟩
  · rintro ⟨t, ht, h, rfl⟩
    exact ⟨(map_mem_map_faces K t).2 ht, fun hft => h (map_subset_map.1 hft)⟩
  · rintro ⟨ha, h, hs⟩
    have e := AbstractSimplicialComplex.map_filter_castSucc (s.erase (Fin.last N))
      (notMem_erase _ _)
    rw [← e] at h hs
    rw [← map_union, map_mem_map_faces] at hs
    exact ⟨_, fun hft => h (map_subset_map.2 hft), hs, by rw [e, insert_erase ha]⟩
  · rintro ⟨t, h, ht, rfl⟩
    have hl : Fin.last N ∉ t.map Fin.castSuccEmb := fun hl => by
      obtain ⟨i, -, hi⟩ := mem_map.1 hl
      exact Fin.castSucc_ne_last i hi
    refine ⟨mem_insert_self _ _, ?_, ?_⟩
    · rw [erase_insert hl, map_subset_map]
      exact h
    · rw [erase_insert hl, ← map_union, map_mem_map_faces]
      exact ht

/-- **The two stellar subdivisions.** For a face `f` with at least two vertices, the complex in
which the new vertex is joined to the proper subsets of `f` is the stellar subdivision on `f`
exactly when `f` is a maximal face. -/
theorem stellar_eq_iff (hf : f ∈ K.faces) (h2 : 1 < f.card) :
    (K.stellar f hf h2).toPreAbstractSimplicialComplex =
        (K.toPreAbstractSimplicialComplex.map Fin.castSucc).stellarSubdivisionB
          (f.map Fin.castSuccEmb) (Fin.last N) ↔
      ∀ t ∈ K.faces, f ⊆ t → t = f := by
  constructor
  · intro h t ht hft
    refine (subset_antisymm hft fun i hi => ?_).symm
    have hi' : insert (Fin.last N) (({i} : Finset (Fin N)).map Fin.castSuccEmb) ∈
        (K.stellar f hf h2).faces := by
      rw [h, mem_stellarSubdivisionB]
      refine Or.inr ⟨{i}, fun hfi => ?_, K.isRelLowerSet_faces ht |>.2 ?_ ?_, rfl⟩
      · exact h2.not_ge ((card_le_card hfi).trans_eq (card_singleton i))
      · exact union_subset (singleton_subset_iff.2 hi) hft
      · exact (singleton_nonempty i).mono subset_union_left
    have hmem : i.castSucc ∈ insert (Fin.last N) (({i} : Finset (Fin N)).map Fin.castSuccEmb) :=
      mem_insert_of_mem (mem_map_of_mem _ (mem_singleton_self i))
    rcases hi' with ⟨t', -, -, e⟩ | ⟨t', ht', e⟩
    · obtain ⟨j, -, hj⟩ := mem_map.1 (e ▸ mem_insert_self (Fin.last N) _)
      exact absurd hj (Fin.castSucc_ne_last j)
    · rcases mem_insert.1 (e ▸ hmem) with hi' | hi'
      · exact absurd hi' (Fin.castSucc_ne_last i)
      · exact ht'.subset ((mem_map' _).1 hi')
  · intro h
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
    rw [mem_stellarSubdivisionB, AbstractSimplicialComplex.mem_stellar]
    refine or_congr_right (exists_congr fun t => ?_)
    rw [← and_assoc]
    refine and_congr_left fun _ => ⟨fun ht => ⟨ht.not_subset, ?_⟩, fun ht => ?_⟩
    · rwa [union_eq_right.2 ht.subset]
    · exact ⟨union_eq_right.1 (h _ ht.2 subset_union_right), ht.1⟩

end Published2.Links.Stellar

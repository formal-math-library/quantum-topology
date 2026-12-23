import Canon.Lemmas.Topology.TetrahedralGluing.Starring
import Canon.SimplicialComplex.Stellar

/-!
# Starring a simplex

`TetrahedralGluing.starFacets F σ m` stars the simplex `σ` at `m` in a finite family `F` of finite
sets, read as the list of the top simplices of a complex.  Officially the stellar subdivision
`PreAbstractSimplicialComplex.stellarSubdivisionB K σ m` is formed on the complex of all simplices.

## Main results

* `Published2.Links.Starring.mem_stellarSubdivisionB_iff`: if the members of `F` generate `K`, then
  those of `starFacets F σ m` generate the stellar subdivision of `K`.
* `Published2.Links.Starring.mem_starFacets_iff`: if `F` consists of the maximal simplices of `K`
  and `m` is a new vertex, then `starFacets F σ m` consists of those of the stellar subdivision.
-/

namespace Published2.Links.Starring

open TetrahedralGluing

variable {U : Type} [DecidableEq U] {K : PreAbstractSimplicialComplex U} {F : Finset (Finset U)}
  {σ t : Finset U} {m : U}

/-- The sets after starring. -/
private theorem mem_starFacets : t ∈ starFacets F σ m ↔
    (t ∈ F ∧ ¬σ ⊆ t) ∨ ∃ s ∈ F, σ ⊆ s ∧ ∃ u ∈ σ, insert m (s.erase u) = t := by
  simp [starFacets, and_assoc]

/-- If the simplices of a complex are the nonempty subsets of the members of `F`, then the simplices
of its stellar subdivision on `σ` at `m` are the nonempty subsets of the members of
`starFacets F σ m`, for all sets `σ` and all `m`. -/
theorem mem_stellarSubdivisionB_iff
    (hF : ∀ t, t ∈ K.faces ↔ t.Nonempty ∧ ∃ s ∈ F, t ⊆ s) (σ : Finset U) (m : U) (t : Finset U) :
    t ∈ (K.stellarSubdivisionB σ m).faces ↔ t.Nonempty ∧ ∃ s ∈ starFacets F σ m, t ⊆ s := by
  constructor
  · rintro (⟨ht, hσ⟩ | ⟨hm, hσ, ht⟩)
    · obtain ⟨hne, s, hs, hts⟩ := (hF t).1 ht
      refine ⟨hne, ?_⟩
      by_cases h : σ ⊆ s
      · obtain ⟨u, hu, hut⟩ := Finset.not_subset.1 hσ
        exact ⟨_, mem_starFacets.2 (.inr ⟨s, hs, h, u, hu, rfl⟩),
          (Finset.subset_erase.2 ⟨hts, hut⟩).trans (Finset.subset_insert _ _)⟩
      · exact ⟨s, mem_starFacets.2 (.inl ⟨hs, h⟩), hts⟩
    · obtain ⟨-, s, hs, hts⟩ := (hF _).1 ht
      obtain ⟨u, hu, hut⟩ := Finset.not_subset.1 hσ
      refine ⟨⟨m, hm⟩, _, mem_starFacets.2 (.inr ⟨s, hs, Finset.subset_union_right.trans hts, u, hu,
        rfl⟩), ?_⟩
      rw [← Finset.insert_erase hm]
      exact Finset.insert_subset_insert m
        (Finset.subset_erase.2 ⟨Finset.subset_union_left.trans hts, hut⟩)
  · rintro ⟨hne, s', hs', hts⟩
    rcases mem_starFacets.1 hs' with ⟨hs, hσ⟩ | ⟨s, hs, hσ, u, hu, rfl⟩
    · exact .inl ⟨(hF t).2 ⟨hne, _, hs, hts⟩, fun h => hσ (h.trans hts)⟩
    · by_cases hm : m ∈ t
      · have h := Finset.subset_insert_iff.1 hts
        refine .inr ⟨hm, fun h' => Finset.notMem_erase u s (h (h' hu)), (hF _).2
          ⟨⟨u, Finset.mem_union_right _ hu⟩, s, hs, ?_⟩⟩
        exact Finset.union_subset (h.trans (Finset.erase_subset _ _)) hσ
      · have h := (Finset.subset_insert_iff_of_notMem hm).1 hts
        exact .inl ⟨(hF t).2 ⟨hne, s, hs, h.trans (Finset.erase_subset _ _)⟩,
          fun h' => Finset.notMem_erase u s (h (h' hu))⟩

/-- If `F` consists of the maximal simplices of a finite complex, then `starFacets F σ m` consists
of the maximal simplices of its stellar subdivision on `σ` at the new vertex `m`. -/
theorem mem_starFacets_iff (hK : K.faces.Finite) (hF : ∀ s, s ∈ F ↔ Maximal (· ∈ K.faces) s)
    (hm : {m} ∉ K.faces) (σ t : Finset U) :
    t ∈ starFacets F σ m ↔ Maximal (· ∈ (K.stellarSubdivisionB σ m).faces) t := by
  have hface : ∀ s ∈ K.faces, m ∉ s := fun s hs h => hm <|
    (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 h) (Finset.singleton_nonempty m)
  have hgen : ∀ t, t ∈ K.faces ↔ t.Nonempty ∧ ∃ s ∈ F, t ⊆ s := fun t => by
    constructor
    · intro ht
      obtain ⟨s, hts, hs⟩ := hK.exists_le_maximal ht
      exact ⟨(K.isRelLowerSet_faces ht).1, s, (hF s).2 hs, hts⟩
    · rintro ⟨hne, s, hs, hts⟩
      exact (K.isRelLowerSet_faces ((hF s).1 hs).1).2 hts hne
  have hanti : ∀ s ∈ starFacets F σ m, ∀ s' ∈ starFacets F σ m, s ⊆ s' → s' ⊆ s := by
    intro s hs s' hs' h
    rcases mem_starFacets.1 hs with ⟨hs, -⟩ | ⟨r, hr, hσ, u, hu, rfl⟩ <;>
      rcases mem_starFacets.1 hs' with ⟨hs', -⟩ | ⟨r', hr', hσ', u', hu', rfl⟩
    · exact ((hF s).1 hs).2 ((hF s').1 hs').1 h
    · have h1 : s ⊆ r'.erase u' :=
        (Finset.subset_insert_iff_of_notMem (hface s ((hF s).1 hs).1)).1 h
      have h2 : r' ⊆ s := ((hF s).1 hs).2 ((hF r').1 hr').1 (h1.trans (Finset.erase_subset _ _))
      exact absurd (h1 (h2 (hσ' hu'))) (Finset.notMem_erase u' r')
    · exact absurd (h (Finset.mem_insert_self m _)) (hface s' ((hF s').1 hs').1)
    · have h1 : r.erase u ⊆ r'.erase u' :=
        (Finset.subset_insert_iff_of_notMem fun hm => hface r ((hF r).1 hr).1
          (Finset.mem_of_mem_erase hm)).1 ((Finset.subset_insert _ _).trans h)
      have h2 : r ⊆ r' := fun x hx => by
        by_cases hxu : x = u
        · exact hxu ▸ hσ' hu
        · exact Finset.mem_of_mem_erase (h1 (Finset.mem_erase.2 ⟨hxu, hx⟩))
      obtain rfl : r = r' := h2.antisymm (((hF r).1 hr).2 ((hF r').1 hr').1 h2)
      obtain rfl : u' = u := by
        by_contra hne
        exact Finset.notMem_erase u' r (h1 (Finset.mem_erase.2 ⟨hne, hσ hu'⟩))
      exact Finset.Subset.rfl
  have hne : ∀ s ∈ starFacets F σ m, s.Nonempty := fun s hs => by
    rcases mem_starFacets.1 hs with ⟨hs, -⟩ | ⟨r, -, -, u, -, rfl⟩
    exacts [(K.isRelLowerSet_faces ((hF s).1 hs).1).1, Finset.insert_nonempty _ _]
  have key := mem_stellarSubdivisionB_iff hgen σ m
  constructor
  · refine fun ht => ⟨(key t).2 ⟨hne t ht, t, ht, Finset.Subset.rfl⟩, fun r hr htr => ?_⟩
    obtain ⟨-, s, hs, hrs⟩ := (key r).1 hr
    exact hrs.trans (hanti t ht s hs (htr.trans hrs))
  · rintro ⟨ht, hmax⟩
    obtain ⟨-, s, hs, hts⟩ := (key t).1 ht
    obtain rfl : t = s := hts.antisymm (hmax ((key s).2 ⟨hne s hs, s, hs, Finset.Subset.rfl⟩) hts)
    exact hs

end Published2.Links.Starring

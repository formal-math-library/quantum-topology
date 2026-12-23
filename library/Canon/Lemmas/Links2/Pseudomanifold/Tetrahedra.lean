import Canon.Lemmas.Links2.PureComplex
import Canon.Published2.Pseudomanifold.Basic
import Canon.Published2.ReducedEuler
import Canon.SimplicialComplex.SingularManifold

/-!
# Sets of tetrahedra

Strongly connected sets of tetrahedra, and the Euler characteristic of the link of a common vertex.
-/

namespace Published2.Pseudomanifold

/-- A set of tetrahedra is connected if any two of them are equal to or share a triangle with a
third one. -/
theorem isStronglyConnected_of_three_le_card_inter {V : Type*} [DecidableEq V]
    {T : Set (Finset V)} (hT : T.Nonempty) (h4 : ∀ t ∈ T, t.card = 4)
    (h : ∀ t ∈ T, ∀ r ∈ T, ∃ q ∈ T, 3 ≤ (t ∩ q).card ∧ 3 ≤ (q ∩ r).card) :
    IsStronglyConnected (SimplicialComplex.generatedBy T) 3 := by
  have hf := PureComplex.facets_generatedBy (d := 3) h4
  have key (s r : PureComplex.facets (SimplicialComplex.generatedBy T) 3)
      (h3 : 3 ≤ ((s : Finset V) ∩ r).card) :
      (dualGraph (SimplicialComplex.generatedBy T) 3).Reachable s r := by
    by_cases hsr : s = r
    · rw [hsr]
    · obtain ⟨u, hu, hu3⟩ := Finset.exists_subset_card_eq h3
      have hus := hu.trans Finset.inter_subset_left
      exact SimpleGraph.Adj.reachable
        ⟨hsr, u, ⟨⟨s, s.2, hus⟩, hu3⟩, hus, hu.trans Finset.inter_subset_right⟩
  refine { preconnected := fun s r => ?_, nonempty := hT.elim fun t ht => ⟨⟨t, hf.ge ht⟩⟩ }
  obtain ⟨q, hq, h1, h2⟩ := h s (hf.le s.2) r (hf.le r.2)
  exact (key s ⟨q, hf.ge hq⟩ h1).trans (key _ r h2)

/-- The reduced Euler characteristic of the link of a vertex `u` is a sum over the sets of vertices of
tetrahedra at `u` that do not contain `u`. -/
theorem reducedEulerChar_link_generatedBy {V : Type*} [DecidableEq V] {T : Finset (Finset V)}
    {u : V} (hu : ∃ t ∈ T, u ∈ t) :
    reducedEulerChar ((SimplicialComplex.generatedBy (T : Set (Finset V))).link {u}) =
      ∑ s ∈ (T.filter (u ∈ ·)).biUnion Finset.powerset with u ∉ s, (-1) ^ (s.card + 1) := by
  rw [reducedEulerChar, ← finsum_mem_coe_finset]
  congr! 3 with s
  simp only [Finset.coe_filter, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter,
    Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨-, hs, -, t, ht, hst⟩)
    · exact ⟨hu.imp fun t ht => ⟨ht, Finset.empty_subset t⟩, Finset.notMem_empty u⟩
    · exact ⟨⟨t, ⟨ht, Finset.singleton_subset_iff.1 (Finset.subset_union_right.trans hst)⟩,
        Finset.subset_union_left.trans hst⟩, Finset.disjoint_singleton_right.1 hs⟩
  · rintro ⟨⟨t, ⟨ht, hut⟩, hst⟩, hs⟩
    exact s.eq_empty_or_nonempty.imp_right fun h => ⟨h, Finset.disjoint_singleton_right.2 hs,
      h.mono Finset.subset_union_left, t, ht,
      Finset.union_subset hst (Finset.singleton_subset_iff.2 hut)⟩

/-- If the reduced Euler characteristic of the link of `u` is one, there is a tetrahedron at `u`. -/
theorem exists_mem_of_reducedEulerChar_link {V : Type*} [DecidableEq V] {T : Finset (Finset V)}
    {u : V}
    (h : reducedEulerChar ((SimplicialComplex.generatedBy (T : Set (Finset V))).link {u}) = 1) :
    ∃ t ∈ T, u ∈ t := by
  by_contra! hT
  have hf : ((SimplicialComplex.generatedBy (T : Set (Finset V))).link {u}).faces = ∅ :=
    Set.eq_empty_of_forall_notMem fun s ⟨_, _, _, t, ht, hst⟩ =>
      hT t ht (Finset.singleton_subset_iff.1 (Finset.subset_union_right.trans hst))
  rw [reducedEulerChar, hf, insert_empty_eq, finsum_mem_singleton] at h
  norm_num at h

end Published2.Pseudomanifold

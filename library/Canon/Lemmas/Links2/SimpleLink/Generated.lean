import Canon.Lemmas.Links2.PureComplex
import Canon.Lemmas.Links2.SimpleLink.Realization

/-!
# The triple edges of a finite set of triangles

They can be counted in the set.  The triangles of a four-simplex are an example in which every edge
is a triple edge.  In the suspension of the edges of a tetrahedron two true vertices are joined by
four triple lines.
-/

namespace Published2.SimpleLink

open SimplicialComplex

variable {V : Type*} [DecidableEq V] {T : Finset (Finset V)}

/-- The triple edges lie in three members of the set. -/
theorem isTripleEdge_generatedBy (h3 : ∀ t ∈ T, t.card = 3) {v w : V} :
    IsTripleEdge (generatedBy (T : Set (Finset V))) {v, w} ↔
      v ≠ w ∧ (T.filter ({v, w} ⊆ ·)).card = 3 := by
  have hf := PureComplex.facets_generatedBy (T := (T : Set (Finset V))) (d := 2) h3
  have hn : {t ∈ PureComplex.facets (generatedBy (T : Set (Finset V))) 2 | {v, w} ⊆ t}.ncard =
      (T.filter ({v, w} ⊆ ·)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter, hf]
    rfl
  rw [IsTripleEdge, hn]
  refine ⟨fun h => ⟨Finset.card_pair_eq_two_iff.1 h.1.2, h.2⟩,
    fun h => ⟨⟨?_, Finset.card_pair h.1⟩, h.2⟩⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (three_pos.trans_eq h.2.symm)
  exact ⟨t, hf.ge (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

/-- So does the number of triple edges at a vertex. -/
theorem ncard_isTripleEdge_generatedBy [Fintype V] (h3 : ∀ t ∈ T, t.card = 3) (v : V) :
    {w | IsTripleEdge (generatedBy (T : Set (Finset V))) {v, w}}.ncard =
      (Finset.univ.filter fun w => v ≠ w ∧ (T.filter ({v, w} ⊆ ·)).card = 3).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp_rw [isTripleEdge_generatedBy h3, Finset.mem_univ, true_and]

/-- The link of a vertex is the graph of the edges of a tetrahedron if it consists of four vertices
and all their edges. -/
theorem nonempty_homeomorph_link_generatedBy {v : V} (c : Fin 4 → V) (hc : Function.Injective c)
    (h : ∀ s : Finset V, (s.Nonempty ∧ v ∉ s ∧ ∃ t ∈ T, insert v s ⊆ t) ↔
      s.Nonempty ∧ s.card ≤ 2 ∧ ∀ x ∈ s, ∃ i, c i = x) :
    Nonempty (SimplicialRealization ((generatedBy (T : Set (Finset V))).link {v}) ≃ₜ
      tetrahedralGraph) := by
  refine Links.SimpleLink.nonempty_homeomorph_tetrahedralGraph hc fun s => Iff.trans ?_ (h s)
  refine and_congr_right fun hs => and_congr Finset.disjoint_singleton_right ?_
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact and_iff_right (Finset.insert_nonempty v s)

/-- The triangles of a four-simplex. -/
def simplexTriangles : Finset (Finset (Fin 5)) :=
  Finset.univ.powersetCard 3

/-- The link of every vertex is the graph of the edges of a tetrahedron. -/
theorem nonempty_homeomorph_link_simplexTriangles (v : Fin 5) :
    Nonempty (SimplicialRealization ((generatedBy
      (simplexTriangles : Set (Finset (Fin 5)))).link {v}) ≃ₜ tetrahedralGraph) :=
  nonempty_homeomorph_link_generatedBy v.succAbove v.succAbove_right_injective
    (by decide +revert)

/-- The suspension of the edges of a tetrahedron: the triangles with one of the vertices `0` and `1`
and two of the vertices `2`, `3`, `4` and `5`. -/
def suspensionTriangles : Finset (Finset (Fin 6)) :=
  {{0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5},
    {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5}}

/-- The link of the two vertices of the suspension is the graph of the edges of a tetrahedron. -/
theorem nonempty_homeomorph_link_suspensionTriangles {v : Fin 6} (hv : v = 0 ∨ v = 1) :
    Nonempty (SimplicialRealization ((generatedBy
      (suspensionTriangles : Set (Finset (Fin 6)))).link {v}) ≃ₜ tetrahedralGraph) := by
  rcases hv with rfl | rfl <;>
  exact nonempty_homeomorph_link_generatedBy ![2, 3, 4, 5] (by decide) (by decide)

end Published2.SimpleLink

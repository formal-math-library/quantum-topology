import Canon.Graph.EdgeList
import Canon.Lemmas.Graph.ComponentLabelling
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange

/-!
# Components of a multigraph given by an edge list

For the multigraph `Graph.Code.toGraph es` coded by a list `es` of pairs of vertices, the number of
connected components of the subgraph spanned by a finite set `A` of edges (positions of the list)
is computed by merging labels along the pairs at the positions in `A`: it is the number of labels
left. The computation runs in the kernel, so the count of a concrete graph is found by `decide`.
-/

namespace Graph

/-- The labels of the vertices after merging along the pairs of the list `es` at the positions in
`A`, starting from all labels distinct. -/
def edgeListLabels {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    Fin n → Fin n :=
  (((List.finRange es.length).filter (· ∈ A)).map fun i => es[i]).foldl mergeLabel id

/-- The number of labels left after merging along the pairs of the list `es` at the positions in
`A`. -/
def edgeListComponents {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) : ℕ :=
  (Finset.univ.image (edgeListLabels es A)).card

/-- The subgraph of the multigraph of an edge list spanned by the edges at the positions in `A`
has as many connected components as labels are left after merging along these edges. -/
theorem natCard_connectedComponent_restrict_toGraph {n : ℕ} (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) :
    Nat.card ((Code.toGraph es).restrict (A : Set (Fin es.length))).toSimpleGraph.ConnectedComponent
      = edgeListComponents es A := by
  rw [natCard_connectedComponent_eq_ncard_image (edgeListLabels es A)]
  · show (edgeListLabels es A '' Set.univ).ncard = _
    rw [edgeListComponents, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ]
  · rintro e x y ⟨heA, hl⟩
    have hmem : es[e] ∈ ((List.finRange es.length).filter (· ∈ A)).map fun i => es[i] :=
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, by simpa using heA⟩, rfl⟩
    have h := foldl_mergeLabel_fst_eq_snd _ id hmem
    have hl' : s(x, y) = s(es[e].1, es[e].2) := hl
    rcases Sym2.eq_iff.mp hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine rel_of_foldl_mergeLabel_eq
      (S := fun a b => ((Code.toGraph es).restrict (A : Set (Fin es.length))).toSimpleGraph.Reachable
        ⟨a, Set.mem_univ a⟩ ⟨b, Set.mem_univ b⟩)
      ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => h.symm, fun h h' => h.trans h'⟩ _ id
      ?_ ?_ hxy
    · intro a b hab
      have hab' : a = b := hab
      subst hab'
      exact SimpleGraph.Reachable.refl _
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hiA : i ∈ A := by simpa using (List.mem_filter.mp hi).2
      exact IsLink.reachable_toSimpleGraph
        (G := (Code.toGraph es).restrict (A : Set (Fin es.length))) (e := i) ⟨hiA, rfl⟩

end Graph

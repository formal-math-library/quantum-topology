import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Subdivide
import Canon.Published3.Graph.InvertedEdge

/-!
# Inverted edges and their subdivision

The proofs call an edge inverted when some element of the group exchanges its ends and all its
translates are edges.  For a group that acts on the graph by automorphisms the translates are edges
anyway, so these are the official inverted edges, and the subdivided graphs are isomorphic.  For
any other action the proof's inverted edges are the official ones with all their translates in the
graph, and this can be fewer.

## Main results

* `Published3.Links.isInverted_iff_translates`: the inverted edges for any action.
* `Published3.Links.exists_isInvertedEdge_not_isInverted`: the condition on the translates matters.
* `Published3.Links.isInverted_iff`: the inverted edges agree for an action on the graph.
* `Published3.Links.subdividedEquiv`: the vertices of the subdivided graphs.
* `Published3.Links.subdivideAdj_iff`: their adjacency.
* `Published3.Links.exists_subdivideIso`: the isomorphism of the subdivided graphs.
-/

open LowDimensionalTopology.Splitting Canon.TreeSplitting

universe u

namespace Published3.Links

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}

/-- For any action on the vertices, the proof's inverted edges are the official ones whose
translates are all edges. -/
theorem isInverted_iff_translates (e : Sym2 V) :
    IsInverted O T e ↔ IsInvertedEdge T O e ∧ ∀ g : O, e.map (g • ·) ∈ T.edgeSet := by
  constructor
  · intro he
    obtain ⟨v, w, rfl, hT, g, hg⟩ := id he
    exact ⟨⟨he.mem_edgeSet, g, v, w, rfl, hg⟩, hT⟩
  · rintro ⟨⟨-, g, v, w, rfl, hg⟩, hT⟩
    exact ⟨v, w, rfl, hT, g, hg⟩

/-- The condition on the translates matters when the action does not preserve the graph: in the
graph with three vertices and one edge, the permutations of the vertices invert the edge, but one of
its translates is no edge. -/
theorem exists_isInvertedEdge_not_isInverted :
    ∃ (T : SimpleGraph (Fin 3)) (e : Sym2 (Fin 3)),
      IsInvertedEdge T (Equiv.Perm (Fin 3)) e ∧ ¬ IsInverted (Equiv.Perm (Fin 3)) T e := by
  refine ⟨SimpleGraph.fromEdgeSet {s(0, 1)}, s(0, 1), ⟨by simp, Equiv.swap 0 1, 0, 1, rfl,
    Equiv.swap_apply_left 0 1, Equiv.swap_apply_right 0 1⟩, fun h => ?_⟩
  have := ((isInverted_iff_translates _).1 h).2 (Equiv.swap 1 2)
  revert this
  simp [Equiv.swap_apply_def]

/-- The inverted edges agree when the action preserves the graph. -/
theorem isInverted_iff (h : PreservesAdj O T) (e : Sym2 V) :
    IsInverted O T e ↔ IsInvertedEdge T O e := by
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨v, w, rfl, -, g, hg⟩ := id he
    exact ⟨he.mem_edgeSet, g, v, w, rfl, hg⟩
  · rintro ⟨he, g, v, w, rfl, hg⟩
    exact ⟨v, w, rfl, fun k => h k he, g, hg⟩

/-- The vertices of the subdivided graphs: the old ones, and one for each inverted edge. -/
def subdividedEquiv (h : PreservesAdj O T) :
    Subdivided O T ≃ V ⊕ {e : T.edgeSet | IsInvertedEdge T O e.1} where
  toFun
    | .old v => .inl v
    | .mid e => .inr ⟨⟨e.1, ((isInverted_iff h e.1).1 e.2).1⟩, (isInverted_iff h e.1).1 e.2⟩
  invFun
    | .inl v => .old v
    | .inr e => .mid ⟨e.1, (isInverted_iff h e.1).2 e.2⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The subdivided graphs have the same adjacency. -/
theorem subdivideAdj_iff (h : PreservesAdj O T) (x y : Subdivided O T) :
    subdivideAdj O T x y ↔
      (subdivideEdges T {e | IsInvertedEdge T O e.1}).Adj (subdividedEquiv h x)
        (subdividedEquiv h y) := by
  cases x <;> cases y
  · exact (and_congr_right fun _ => not_congr (isInverted_iff h _)).trans exists_prop.symm
  all_goals exact Iff.rfl

/-- **The subdivided graphs are isomorphic**, by an isomorphism that fixes the old vertices. -/
theorem exists_subdivideIso (h : PreservesAdj O T) :
    ∃ f : subdivide O T ≃g subdivideEdges T {e | IsInvertedEdge T O e.1},
      ∀ v, f (.old v) = .inl v :=
  ⟨⟨subdividedEquiv h, (subdivideAdj_iff h _ _).symm⟩, fun _ => rfl⟩

end Published3.Links

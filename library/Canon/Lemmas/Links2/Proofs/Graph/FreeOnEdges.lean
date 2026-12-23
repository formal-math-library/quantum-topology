/-
Simple trees with an action that is free on the edges.
-/
import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Canon.Lemmas.Links2.Proofs.Graph.NoInversion

/-!
# Simple trees with an action that is free on the edges

The proofs about moves of trees use simple graphs which are trees, with an action on the vertices
such that only the unit maps an edge to itself, in either direction.  These are the official trees
with an action that is free on the edges: the action on the vertices extends to the oriented edges.

## Main result

* `Published2.Links.Graph.isFreeOnEdges_iff`
-/

namespace Published2.Links.Graph

open Published2.Graph TreeAction

universe u v

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}

/-- **Free actions on the edges of a tree.** A group which acts on the vertices of a simple graph
acts on a tree and freely on its edges, in the sense of the proofs, exactly when its action belongs
to an official action on the graph of oriented edges which is free on the edges of a tree. -/
theorem isFreeOnEdges_iff :
    IsFreeOnEdges G T ↔ ∃ _ : MulAction G T.Dart, IsEdgeFreeTree G (ofSimpleGraph T) := by
  constructor
  · intro h
    let _ := dartAction (G := G) (T := T) fun g _ _ hxy => h.adj g hxy
    have key : ∀ (g : G) (e : T.Dart), (g • e).edge = e.edge → g = 1 := fun g e he =>
      h.eq_one e.adj he
    refine ⟨inferInstance, { isTree_ofSimpleGraph_iff.2 h.isTree with
      target_smul := fun _ _ => rfl
      reverse_smul := fun _ _ => rfl
      smul_ne_reverse := fun g e he => ?_
      eq_one_of_smul_eq := fun g e he => key g e (congrArg SimpleGraph.Dart.edge he) }⟩
    have hg := key g e ((congrArg SimpleGraph.Dart.edge he).trans e.edge_symm)
    rw [hg, one_smul] at he
    exact e.symm_ne he.symm
  · rintro ⟨_, h⟩
    refine ⟨isTree_ofSimpleGraph_iff.1 h.toIsTree, fun g x y hxy =>
      preservesAdj_iff.2 ⟨_, h.toIsAction⟩ g hxy, fun g x y hxy he => ?_⟩
    let e : T.Dart := ⟨(x, y), hxy⟩
    have hge : (g • e).edge = e.edge := by
      rw [SimpleGraph.Dart.edge, smul_dart_eq h.toIsAction]
      exact he
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 hge with h1 | h1
    · exact h.eq_one_of_smul_eq g e h1
    · exact (h.smul_ne_reverse g e h1).elim

end Published2.Links.Graph

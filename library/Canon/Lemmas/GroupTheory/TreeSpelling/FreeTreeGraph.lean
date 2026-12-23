/-
The simple graph of a tree with free edges.
-/
import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeTree

/-!
# The simple graph of a tree with free edges

A tree given by edges with colourings, with an action that is free on the edges, is a tree as a
simple graph, on whose edges the group acts freely in the sense of `TreeAction.IsFreeOnEdges`.

## Main results

* `TreeSpelling.FreeTree.isFreeOnEdges_graph`

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling.FreeTree

open NormalSurfaces.Haken

universe u v w

variable {G : Type u} {E : Type w} {V : Type v} [Group G] [MulAction G E] [MulAction G V]
  (T : FreeTree G E V)

/-- Two vertices are adjacent when an edge has them as ends. -/
def graph : SimpleGraph V where
  Adj x y := ∃ e b, T.ends e (!b) = x ∧ T.ends e b = y
  symm := ⟨fun x y ⟨e, b, hx, hy⟩ => ⟨e, !b, by rw [Bool.not_not, hy], hx⟩⟩
  loopless := ⟨fun x ⟨e, b, hx, hy⟩ => by
    simpa [T.colour_self] using congrArg (T.colour e) (hx.trans hy.symm)⟩

/-- Two edges with the same ends are equal. -/
theorem eq_of_ends {e f : E} {b c : Bool}
    (h : s(T.ends e (!b), T.ends e b) = s(T.ends f (!c), T.ends f c)) : e = f := by
  by_contra hne
  have ho := T.colour_other e f (Ne.symm hne) c
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [← h₁, ← h₂, T.colour_self, T.colour_self] at ho <;> simp at ho

/-- **The graph is a tree with free edges.** -/
theorem isFreeOnEdges_graph [Nonempty V] : TreeAction.IsFreeOnEdges G T.graph := by
  refine ⟨⟨{ preconnected := fun x y => ?_, nonempty := ‹_› }, ?_⟩, fun g x y ⟨e, b, hx, hy⟩ => ?_, fun g x y ⟨e, b, hx, hy⟩ hg => ?_⟩
  · obtain ⟨l, hl⟩ := T.connected x y
    induction l generalizing x with
    | nil => obtain rfl : x = y := hl; rfl
    | cons s l ih =>
      exact (show T.graph.Adj x _ from ⟨s.1, s.2, hl.1, rfl⟩).reachable.trans (ih _ hl.2)
  · refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun x y ⟨e, b, hx, hy⟩ =>
      SimpleGraph.isBridge_iff.2 fun hr => ?_
    suffices T.colour e x = T.colour e y by
      rw [← hx, ← hy, T.colour_self, T.colour_self] at this
      simp at this
    suffices ∀ {u v : V}, (T.graph.deleteEdges {s(x, y)}).Walk u v →
        T.colour e u = T.colour e v from hr.elim this
    intro u v p
    induction p with
    | nil => rfl
    | @cons u v _ huv _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨⟨f, c, hu, hv⟩, hne⟩ := SimpleGraph.deleteEdges_adj.1 huv
      have hfe : f ≠ e := fun h => by
        subst h
        refine hne ?_
        rw [Set.mem_singleton_iff, ← hu, ← hv, ← hx, ← hy, Sym2.eq_iff]
        rcases eq_or_ne c b with rfl | hcb
        · exact Or.inl ⟨rfl, rfl⟩
        · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
          exact Or.inr ⟨by rw [Bool.not_not], rfl⟩
      rw [← hu, ← hv]
      exact (T.colour_other e f hfe c).symm
  · exact ⟨g • e, b, by rw [T.ends_smul, hx], by rw [T.ends_smul, hy]⟩
  · refine T.free g e (T.eq_of_ends (b := b) (c := b) ?_)
    rw [T.ends_smul, T.ends_smul, hx, hy]
    exact hg

end TreeSpelling.FreeTree

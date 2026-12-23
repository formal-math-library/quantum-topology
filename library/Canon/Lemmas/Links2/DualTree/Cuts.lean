/-
A graph in which every edge is cut out by a set of vertices is a forest.
-/
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Graphs whose edges are cuts

For each edge `e` of a graph let `A e` be a set of vertices with `e` the only edge between `A e` and
its complement.  Then the graph has neither loops nor multiple edges nor circuits.

* `Published2.DualTree.simple_of_cuts`: the graph is simple.
* `Published2.DualTree.isAcyclic_of_cuts`: it is a forest.
-/

namespace Published2.DualTree

variable {α β : Type*} {G : Graph α β} {A : β → Set α}
  (h : ∀ e v w, G.IsLink e v w → (v ∈ A e ↔ w ∉ A e))
  (h' : ∀ e f v w, f ≠ e → G.IsLink f v w → (v ∈ A e ↔ w ∈ A e))

include h h'

/-- A graph is simple if each of its edges is the only one between some set of vertices and its
complement. -/
theorem simple_of_cuts : G.Simple where
  not_isLoopAt e v hv := by
    have := h e v v hv
    tauto
  eq_of_isLink e f v w he hf := by
    by_contra hne
    have h1 := h e v w he
    have h2 := h' e f v w (Ne.symm hne) hf
    tauto

/-- A graph is a forest if each of its edges is the only one between some set of vertices and its
complement. -/
theorem isAcyclic_of_cuts : G.toSimpleGraph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro v w ⟨hne, e, he⟩
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have key : ∀ {a b : G.vertexSet} (_ : (G.toSimpleGraph.deleteEdges {s(v, w)}).Walk a b),
      ((a : α) ∈ A e ↔ (b : α) ∈ A e) := by
    intro a b q
    induction q with
    | nil => rfl
    | cons hab _ ih =>
      rw [SimpleGraph.deleteEdges_adj] at hab
      obtain ⟨⟨-, f, hf⟩, hab⟩ := hab
      refine (h' e f _ _ ?_ hf).trans ih
      rintro rfl
      refine hab (Sym2.eq_iff.2 ?_)
      exact (hf.eq_and_eq_or_eq_and_eq he).imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
        fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩
  have h1 := h e v w he
  have h2 := key p
  tauto

end Published2.DualTree

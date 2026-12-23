import Canon.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.GlueFuse

/-!
# Components without univalent vertices under the relations of chord diagrams

A connected component of the dashed graph of a chord diagram with support a 1-manifold that has
no univalent vertex does not meet the support. Whether a diagram has such a component is not
changed by the identification of diagrams, nor by the moves of the relations AS, IHX and STU:
every trivalent vertex is joined to a univalent vertex before a move exactly when this holds
after it.
-/

namespace Jacobi

namespace ListedDiagram

open Diagram

variable {X : Type}

/-- Identified chord diagrams have a univalent vertex in every component together. -/
theorem forall_exists_linked_iff_of_iso {closed : X → Bool} {D E : ListedDiagram X}
    (h : Iso closed D E) :
    (∀ v : E.V, ∃ l : E.L, E.graph.Linked (Sum.inl v) (Sum.inr l)) ↔
      ∀ v : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl v) (Sum.inr l) := by
  obtain ⟨f, g, hg, -⟩ := h
  rw [hg]
  exact forall_exists_linked_map_iff D.graph f g

/-- Reversing the cyclic order at a trivalent vertex does not change whether every component has
a univalent vertex. -/
theorem forall_exists_linked_swapSlots_iff (D : ListedDiagram X) (v : D.V) (i j : Fin 3) :
    (∀ u : D.V, ∃ l : D.L, (D.swapSlots v i j).graph.Linked (Sum.inl u) (Sum.inr l)) ↔
      ∀ u : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl u) (Sum.inr l) :=
  forall_exists_linked_conj_swap_iff D.graph (Sum.inl (v, i)) (Sum.inl (v, j))
    (Linked.refl _ _) (Linked.refl _ _)

/-- When an edge joins slot `0` of `v` to slot `0` of `w`, an exchange of the partners of two
other half-edges at `v` and at `w` does not change whether every component has a univalent
vertex. -/
theorem forall_exists_linked_conj_swap_iff_of_pair (D : ListedDiagram X) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {a b : Fin 3} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    (∀ u : D.V, ∃ l : D.L,
        (D.conj (Equiv.swap (Sum.inl (v, a)) (Sum.inl (w, b)))).graph.Linked
          (Sum.inl u) (Sum.inr l)) ↔
      ∀ u : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl u) (Sum.inr l) := by
  refine forall_exists_linked_conj_swap_iff D.graph _ _ ?_ ?_
  · have h := D.graph.linked_pair (Sum.inl (v, 0))
    rwa [hD] at h
  · have e1 : Equiv.swap (Sum.inl (v, a) : HalfEdge D.V D.L) (Sum.inl (w, b)) (Sum.inl (v, 0))
        = Sum.inl (v, 0) := by
      apply Equiv.swap_apply_of_ne_of_ne
      · simp [Ne.symm ha]
      · simp [Ne.symm hb]
    have e2 : Equiv.swap (Sum.inl (v, a) : HalfEdge D.V D.L) (Sum.inl (w, b)) (Sum.inl (w, 0))
        = Sum.inl (w, 0) := by
      apply Equiv.swap_apply_of_ne_of_ne
      · simp [Ne.symm ha]
      · simp [Ne.symm hb]
    have h1 := map_pair_apply (Equiv.swap (Sum.inl (v, a) : HalfEdge D.V D.L) (Sum.inl (w, b)))
      D.graph (Sum.inl (v, 0))
    rw [e1, hD, e2] at h1
    have h := (D.graph.conj (Equiv.swap (Sum.inl (v, a)) (Sum.inl (w, b)))).linked_pair
      (Sum.inl (v, 0))
    rwa [h1] at h

/-- The diagram `H` of an IHX relation has a univalent vertex in every component exactly when
the diagram `I` has. -/
theorem forall_exists_linked_ihxH_iff (D : ListedDiagram X) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (∀ u : D.V, ∃ l : D.L, (D.ihxH v w).graph.Linked (Sum.inl u) (Sum.inr l)) ↔
      ∀ u : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl u) (Sum.inr l) :=
  (forall_exists_linked_swapSlots_iff
      ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2) w 1 2).trans
    ((forall_exists_linked_swapSlots_iff
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) v 1 2).trans
      (forall_exists_linked_conj_swap_iff_of_pair D hD (a := 2) (b := 2) (by decide)
        (by decide)))

/-- The diagram `X` of an IHX relation has a univalent vertex in every component exactly when
the diagram `I` has. -/
theorem forall_exists_linked_ihxX_iff (D : ListedDiagram X) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (∀ u : D.V, ∃ l : D.L, (D.ihxX v w).graph.Linked (Sum.inl u) (Sum.inr l)) ↔
      ∀ u : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl u) (Sum.inr l) :=
  (forall_exists_linked_swapSlots_iff
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w 1 2).trans
    (forall_exists_linked_conj_swap_iff_of_pair D hD (a := 2) (b := 1) (by decide) (by decide))

/-- Merging two univalent vertices at a new trivalent vertex does not change whether every
component has a univalent vertex. -/
theorem forall_exists_linked_fuse_iff (D : ListedDiagram X) {p q : D.L} (hpq : p ≠ q) :
    (∀ u : Option D.V, ∃ l : {l : D.L // l ≠ q},
        (D.fuse p q hpq).graph.Linked (Sum.inl u) (Sum.inr l)) ↔
      ∀ u : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl u) (Sum.inr l) :=
  fuseGraph_legLinked_iff D.graph p q hpq

end ListedDiagram

end Jacobi

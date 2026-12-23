/-
A trivalent graph with several components is a product in the algebra of graphs.
-/
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.Linked

/-!
# Disconnected trivalent graphs are products

The edges of a trivalent graph that is neither empty nor connected split into those of two graphs
that are not empty, so its class in the algebra `A(∅; R)` is the product of their classes.

## Main results

* `FurtherNotions.exists_relabel_closedSum_eq`: a graph is the disjoint union of its parts on a union of
  components and on the other vertices.
* `FurtherNotions.exists_of_eq_mul`: the class of a disconnected graph is a product.
-/

noncomputable section

namespace FurtherNotions

open Jacobi Diagram

variable {V : Type*}

/-- The half-edges at the vertices in `P`. -/
private def halfEdgesAt (P : V → Prop) :
    {x : HalfEdge V Empty // x.elim (fun p => P p.1) Empty.elim} ≃ HalfEdge {v // P v} Empty where
  toFun
    | ⟨Sum.inl (v, i), h⟩ => Sum.inl (⟨v, h⟩, i)
  invFun
    | Sum.inl (v, i) => ⟨Sum.inl (v.1, i), v.2⟩
  left_inv := by rintro ⟨⟨v, i⟩ | l, h⟩ <;> [rfl; exact l.elim]
  right_inv := by rintro (⟨v, i⟩ | l) <;> [rfl; exact l.elim]

/-- A trivalent graph is the disjoint union of its parts on a union `P` of components and on the
other vertices. -/
theorem exists_relabel_closedSum_eq (D : Diagram V Empty) (P : V → Prop) [DecidablePred P]
    (hP : ∀ v w i j, D.pair (Sum.inl (v, i)) = Sum.inl (w, j) → (P v ↔ P w)) :
    ∃ (E : Diagram {v // P v} Empty) (F : Diagram {v // ¬ P v} Empty),
      (E.closedSum F).relabel (Equiv.sumCompl P) = D := by
  have := D.finite_vertices
  have hQ : ∀ x : HalfEdge V Empty, (D.pair x).elim (fun p => P p.1) Empty.elim ↔
      x.elim (fun p => P p.1) Empty.elim := by
    rintro (⟨v, i⟩ | l)
    · rcases h : D.pair (Sum.inl (v, i)) with ⟨w, j⟩ | l
      · exact (hP v w i j h).symm
      · exact l.elim
    · exact l.elim
  have hQ' : ∀ x : HalfEdge V Empty, (D.pair x).elim (fun p => ¬ P p.1) Empty.elim ↔
      x.elim (fun p => ¬ P p.1) Empty.elim := by
    rintro (⟨v, i⟩ | l)
    · rcases h : D.pair (Sum.inl (v, i)) with ⟨w, j⟩ | l
      · exact not_congr (hP v w i j h).symm
      · exact l.elim
    · exact l.elim
  refine ⟨ofPerm (halfEdgesAt P) (D.pair.subtypePerm hQ)
      (fun a => Subtype.ext (D.pair_pair a)) fun a h => D.pair_ne a (congrArg Subtype.val h),
    ofPerm (halfEdgesAt fun v => ¬ P v) (D.pair.subtypePerm hQ')
      (fun a => Subtype.ext (D.pair_pair a)) fun a h => D.pair_ne a (congrArg Subtype.val h), ?_⟩
  have inl : ∀ z : {x : HalfEdge V Empty // x.elim (fun p => P p.1) Empty.elim},
      vertexEquiv Empty (Equiv.sumCompl P) (closedInl _ _ (halfEdgesAt P z)) = z.1 := by
    rintro ⟨⟨v, i⟩ | l, h⟩ <;> [rfl; exact l.elim]
  have inr : ∀ z : {x : HalfEdge V Empty // x.elim (fun p => ¬ P p.1) Empty.elim},
      vertexEquiv Empty (Equiv.sumCompl P)
        (closedInr _ _ (halfEdgesAt (fun v => ¬ P v) z)) = z.1 := by
    rintro ⟨⟨v, i⟩ | l, h⟩ <;> [rfl; exact l.elim]
  ext x
  rcases x with ⟨v, i⟩ | l
  · by_cases hv : P v
    · refine (relabel_pair_inl (Equiv.sumCompl P) _ (Sum.inl ⟨v, hv⟩) i).trans ?_
      rw [closedSum_pair_inl]
      exact inl _
    · refine (relabel_pair_inl (Equiv.sumCompl P) _ (Sum.inr ⟨v, hv⟩) i).trans ?_
      rw [closedSum_pair_inr]
      exact inr _
  · exact l.elim

/-- The class of a trivalent graph that is neither empty nor connected is the product of the classes
of two graphs that are not empty. -/
theorem exists_of_eq_mul (R : Type*) [CommRing R] {n : ℕ} (D : Diagram (Fin (n + 1)) Empty)
    (hD : ¬ D.Connected) :
    ∃ (a b : ℕ) (E : Diagram (Fin (a + 1)) Empty) (F : Diagram (Fin (b + 1)) Empty),
      Space.of R (n + 1) D = Space.of R (a + 1) E * Space.of R (b + 1) F := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, ¬ D.Linked (Sum.inl 0) (Sum.inl w) := by
    by_contra! h
    refine hD ⟨⟨Sum.inl 0⟩, ?_⟩
    rintro (v | l) (w | l) <;>
      [exact (h v).symm.trans (h w); exact l.elim; exact l.elim; exact l.elim]
  obtain ⟨E, F, h⟩ := exists_relabel_closedSum_eq D (fun v => D.Linked (Sum.inl 0) (Sum.inl v))
    fun v w i j h => by
      have h' : D.Linked (Sum.inl v) (Sum.inl w) := by
        simpa [h, vertexOf] using D.linked_pair (Sum.inl (v, i))
      exact ⟨fun hv => hv.trans h', fun hw => hw.trans h'.symm⟩
  have : Nonempty {v // D.Linked (Sum.inl 0) (Sum.inl v)} := ⟨0, Linked.refl D _⟩
  have : Nonempty {v // ¬ D.Linked (Sum.inl 0) (Sum.inl v)} := ⟨w, hw⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := {v // D.Linked (Sum.inl 0) (Sum.inl v)}))
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := {v // ¬ D.Linked (Sum.inl 0) (Sum.inl v)}))
  refine ⟨a, b, E.relabel (Fintype.equivFinOfCardEq ha),
    F.relabel (Fintype.equivFinOfCardEq hb), ?_⟩
  rw [← cls_eq_of, ← cls_eq_of, Space.cls_mul_cls, ← cls_fin, ← cls_relabel _ (Equiv.sumCompl _), h]

end FurtherNotions

/-
Classes of diagrams on lines with the legs ordered by signs.
-/
import Canon.Lemmas.Jacobi.Strands.Plane
import Canon.Lemmas.Jacobi.Invariance.IHXCancel
import Canon.Jacobi.StrandAlgebra
import Mathlib.Data.List.Sort

/-!
# Classes on lines with ordered legs

The signs of the differences of heights of the legs on one line say which is above which.  A leg's
rank is the number of legs below it; the diagram on the intervals lists the legs of a line by rank.
For signs that come from heights this is the order of the heights.

## Main definitions

* `Jacobi.Strands.legRank`, `Jacobi.Strands.orderedLegs`
* `Jacobi.Strands.orderClass`: the class; zero if a component has no leg.
* `Jacobi.Strands.orderWeight`: a linear function of the class.

## Main results

* `Jacobi.Strands.orderClass_ihx`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (D : Diagram (Fin t) (Fin s)) (col : Fin s → Fin n)

/-- The number of legs below a leg. -/
def legRank (σ : LegPair col → SignType) (l : Fin s) : ℕ :=
  (Finset.univ.filter fun q : LegPair col => q.1.2 = l ∧ σ q = 1).card

/-- The legs of a line by their rank. -/
def orderedLegs (σ : LegPair col → SignType) (i : Fin n) : List (Fin s) :=
  (Finset.univ.filter fun l => col l = i).toList.mergeSort
    fun a b => decide (legRank col σ a ≤ legRank col σ b)

theorem mem_orderedLegs {σ : LegPair col → SignType} {i : Fin n} {l : Fin s} :
    l ∈ orderedLegs col σ i ↔ col l = i := by
  rw [orderedLegs, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_filter,
    and_iff_right (Finset.mem_univ _)]

theorem nodup_orderedLegs (σ : LegPair col → SignType) (i : Fin n) :
    (orderedLegs col σ i).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

/-- The diagram on the intervals. -/
def orderDiagram (h : D.IsLegLinked) (σ : LegPair col → SignType) : TangleDiagram (Fin n) where
  V := Fin t
  L := Fin s
  graph := D
  legs := orderedLegs col σ
  legs_nodup := nodup_orderedLegs col σ
  legs_disjoint _ _ hij _ ha hb :=
    hij ((mem_orderedLegs col).1 ha ▸ (mem_orderedLegs col).1 hb ▸ rfl)
  legs_cover l := ⟨col l, (mem_orderedLegs col).2 rfl⟩
  linked_leg := h

/-- The class of a diagram on the intervals with the legs ordered by signs. -/
def orderClass (σ : LegPair col → SignType) :
    TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) :=
  if h : D.IsLegLinked then TangleSpace.of ℝ _ (orderDiagram D col h σ) else 0

/-- A linear function of the class as a function of the signs. -/
def orderWeight (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)
    (σ : LegPair col → SignType) : ℝ :=
  f (orderClass D col σ)

variable (σ : LegPair col → SignType)

/-- AS for the classes on lines. -/
theorem orderClass_conj_swap (a : Fin t) {i j : Fin 3} (hij : i ≠ j) :
    orderClass (D.conj (Equiv.swap (Sum.inl (a, i)) (Sum.inl (a, j)))) col σ =
      -orderClass D col σ := by
  set E := D.conj (Equiv.swap (Sum.inl (a, i)) (Sum.inl (a, j))) with hE
  have hback : E.conj (Equiv.swap (Sum.inl (a, i)) (Sum.inl (a, j))) = D := by
    rw [hE, ← conj_mul, Equiv.swap_mul_self, conj_one]
  by_cases h : D.IsLegLinked
  · have h' : E.IsLegLinked := fun u => (h u).imp fun _ hl => Linked.conj_swap_slots a i j hl
    rw [orderClass, orderClass, dif_pos h, dif_pos h', ← TangleSpace.of_swapSlots _ a hij]
    rfl
  · have h' : ¬E.IsLegLinked := fun h' => h fun u => (h' u).imp fun _ hl =>
      hback ▸ Linked.conj_swap_slots a i j hl
    rw [orderClass, orderClass, dif_neg h, dif_neg h', neg_zero]

/-- A cyclic shift of the slots keeps the class. -/
theorem orderClass_conj_slotShift (a : Fin t) (i : Fin 3) :
    orderClass (D.conj (Invariance.slotShift a i)) col σ = orderClass D col σ := by
  rw [Invariance.slotShift_eq]
  split_ifs with h
  · rw [conj_one]
  · rw [conj_mul, orderClass_conj_swap _ _ _ a (Ne.symm (neg_ne_zero.2 h)),
      orderClass_conj_swap _ _ _ a (Ne.symm h), neg_neg]

/-- IHX for an edge joining the slots `0`. -/
theorem orderClass_ihx_zero {a b : Fin t} (hab : a ≠ b)
    (hD : D.pair (Sum.inl (a, 0)) = Sum.inl (b, 0)) :
    orderClass D col σ =
      orderClass (D.conj (Equiv.swap (Sum.inl (a, 2)) (Sum.inl (b, 1)))) col σ +
        orderClass (D.conj (Equiv.swap (Sum.inl (a, 2)) (Sum.inl (b, 2)))) col σ := by
  by_cases h : D.IsLegLinked
  · have h' : ∀ j : Fin 3, j ≠ 0 →
        (D.conj (Equiv.swap (Sum.inl (a, 2)) (Sum.inl (b, j)))).IsLegLinked :=
      fun j hj u => (h u).imp fun _ hl => Linked.conj_swap_ihx hD (by decide) hj hl
    rw [orderClass, orderClass, orderClass, dif_pos h, dif_pos (h' 1 (by decide)),
      dif_pos (h' 2 (by decide)), TangleSpace.of_ihx (orderDiagram D col h σ) hD hab]
    rfl
  · have h' : ∀ j : Fin 3, j ≠ 0 →
        ¬(D.conj (Equiv.swap (Sum.inl (a, 2)) (Sum.inl (b, j)))).IsLegLinked := by
      intro j hj hl'
      refine h fun u => (hl' u).imp fun _ hl => ?_
      have hne : ∀ x : Fin t, Sum.inl (a, 2) ≠ (Sum.inl (x, 0) : HalfEdge (Fin t) (Fin s)) ∧
          Sum.inl (b, j) ≠ (Sum.inl (x, 0) : HalfEdge (Fin t) (Fin s)) := fun x =>
        ⟨fun e => by simp at e, fun e => by simp [hj] at e⟩
      have hE : (D.conj (Equiv.swap (Sum.inl (a, 2)) (Sum.inl (b, j)))).pair (Sum.inl (a, 0)) =
          Sum.inl (b, 0) := by
        rw [conj, map_pair, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne (hne a).1.symm (hne a).2.symm, hD,
          Equiv.swap_apply_of_ne_of_ne (hne b).1.symm (hne b).2.symm]
      have := Linked.conj_swap_ihx hE (show (2 : Fin 3) ≠ 0 by decide) hj hl
      rwa [← conj_mul, Equiv.swap_mul_self, conj_one] at this
    rw [orderClass, orderClass, orderClass, dif_neg h, dif_neg (h' 1 (by decide)),
      dif_neg (h' 2 (by decide)), add_zero]

/-- IHX for an edge in any slots. -/
theorem orderClass_ihx {a b : Fin t} (hab : a ≠ b) {i j : Fin 3}
    (hD : D.pair (Sum.inl (a, i)) = Sum.inl (b, j)) :
    orderClass D col σ =
      orderClass (D.conj (Equiv.swap (Sum.inl (a, i + 2)) (Sum.inl (b, j + 1)))) col σ +
        orderClass (D.conj (Equiv.swap (Sum.inl (a, i + 2)) (Sum.inl (b, j + 2)))) col σ := by
  set g : Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
    Invariance.slotShift a (-i) * Invariance.slotShift b (-j) with hg
  have hga : ∀ x, g (Sum.inl (a, x)) = Sum.inl (a, x - i) := fun x => by
    rw [hg, Equiv.Perm.mul_apply, Invariance.slotShift_of_ne hab, Invariance.slotShift_self,
      sub_eq_add_neg]
  have hgb : ∀ x, g (Sum.inl (b, x)) = Sum.inl (b, x - j) := fun x => by
    rw [hg, Equiv.Perm.mul_apply, Invariance.slotShift_self, Invariance.slotShift_of_ne hab.symm,
      sub_eq_add_neg]
  have hcl : ∀ E : Diagram (Fin t) (Fin s), orderClass (E.conj g) col σ = orderClass E col σ :=
    fun E => by rw [hg, conj_mul, orderClass_conj_slotShift, orderClass_conj_slotShift]
  have h0 : (D.conj g).pair (Sum.inl (a, 0)) = Sum.inl (b, 0) := by
    rw [show (Sum.inl (a, (0 : Fin 3)) : HalfEdge (Fin t) (Fin s)) = g (Sum.inl (a, i)) by
      rw [hga, sub_self], conj, map_pair_apply, hD, hgb, sub_self]
  have hsw : ∀ x : Fin 3, ((D.conj g).conj (Equiv.swap (Sum.inl (a, 2)) (Sum.inl (b, x)))) =
      (D.conj (Equiv.swap (Sum.inl (a, i + 2)) (Sum.inl (b, j + x)))).conj g := fun x => by
    rw [← conj_mul, ← conj_mul, Equiv.mul_swap_eq_swap_mul, hga, hgb, add_sub_cancel_left,
      add_sub_cancel_left]
  have h := orderClass_ihx_zero (D.conj g) col σ hab h0
  rwa [hsw, hsw, hcl, hcl, hcl] at h

end Jacobi.Strands

end

/-
The class of two pieces of which one is wholly above the other.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Canon.Lemmas.Jacobi.Strands.Plane.Pair
import Canon.Lemmas.Jacobi.Strands.Plane.Sorted
import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Canon.Lemmas.Jacobi.Sum

/-!
# Two pieces one above the other

If each piece has its legs in the order of their numbers and on every line one piece is above the
other, the class of the union is the product of the classes, so the weight is a linear function of
the product of the values times the numbers of namings.

## Main results

* `Jacobi.Strands.orderClass_pair`
* `Jacobi.Strands.pairWeight_of_above`, `Jacobi.Strands.pairWeight_of_below`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram TangleDiagram

variable {n : ℕ} (P Q : Piece n)

/-- A leg of the first piece and one of the second on its line. -/
def IsAcross (q : LegPair (pairCol P Q)) : Prop :=
  ∃ a b, q.1 = (Fin.castAdd (Q.s + 1) a, Fin.natAdd (P.s + 1) b)

/-- The legs of a piece on a line, upwards. -/
abbrev lineLegs (i : Fin n) : List (Fin (P.s + 1)) :=
  (List.finRange (P.s + 1)).filter fun l => P.col l = i

theorem pairDiagram_eq : pairDiagram P Q =
    (P.graph.sum Q.graph).map (halfEdgeEquiv finSumFinEquiv finSumFinEquiv) := rfl

theorem isLegLinked_pairDiagram : (pairDiagram P Q).IsLegLinked :=
  Invariance.isLegLinked_rename _ _ (TangleDiagram.stack P.diagram Q.diagram).linked_leg

theorem namingCount_ne_zero : (P.namingCount : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (by norm_num)))

/-- The class of the stack from the values. -/
theorem of_stack_diagram :
    (TangleSpace.of ℝ _ (TangleDiagram.stack P.diagram Q.diagram) :
        TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)) =
      ((P.namingCount : ℝ) * Q.namingCount) • (P.value * Q.value) := by
  simp only [Piece.value, smul_mul_assoc, mul_smul_comm, of_mul_of, smul_smul]
  rw [show (P.namingCount : ℝ) * Q.namingCount * ((Q.namingCount : ℝ)⁻¹ * (P.namingCount : ℝ)⁻¹) = 1
    by field_simp [namingCount_ne_zero P, namingCount_ne_zero Q], one_smul]

variable {P Q} {σ : LegPair (pairCol P Q) → SignType}
  (hP : indexOrder P.col (fun z => σ (LegPair.inLeft P Q z)) = 1)
  (hQ : indexOrder Q.col (fun z => σ (LegPair.inRight P Q z)) = 1)
  (hanti : ∀ q q' : LegPair (pairCol P Q), q'.1 = q.1.swap → σ q' = -σ q)
include hP hQ hanti

omit hQ in
theorem pairwise_left (i : Fin n) :
    ((lineLegs P i).map (Fin.castAdd (Q.s + 1))).Pairwise
      fun a b =>
      ∀ q : LegPair (pairCol P Q), (q.1 = (a, b) → σ q = 1) ∧ (q.1 = (b, a) → σ q ≠ 1) := by
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_
    ((List.pairwise_lt_finRange (P.s + 1)).filter (fun l => decide (P.col l = i))))
  intro x y hx hy hxy q
  simp only [List.mem_filter, decide_eq_true_eq] at hx hy
  have h1 := indexOrder_eq_one_iff.1 hP ⟨(x, y), hxy.ne, hx.2.trans hy.2.symm⟩ hxy
  refine ⟨fun e => ?_, fun e h => ?_⟩
  · rwa [show q = LegPair.inLeft P Q ⟨(x, y), hxy.ne, hx.2.trans hy.2.symm⟩ from Subtype.ext e]
  · rw [hanti q (LegPair.inLeft P Q ⟨(x, y), hxy.ne, hx.2.trans hy.2.symm⟩) (by rw [e]; rfl),
      h] at h1
    exact absurd h1 (by decide)

omit hP in
theorem pairwise_right (i : Fin n) :
    ((lineLegs Q i).map (Fin.natAdd (P.s + 1))).Pairwise
      fun a b =>
      ∀ q : LegPair (pairCol P Q), (q.1 = (a, b) → σ q = 1) ∧ (q.1 = (b, a) → σ q ≠ 1) := by
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_
    ((List.pairwise_lt_finRange (Q.s + 1)).filter (fun l => decide (Q.col l = i))))
  intro x y hx hy hxy q
  simp only [List.mem_filter, decide_eq_true_eq] at hx hy
  have h1 := indexOrder_eq_one_iff.1 hQ ⟨(x, y), hxy.ne, hx.2.trans hy.2.symm⟩ hxy
  refine ⟨fun e => ?_, fun e h => ?_⟩
  · rwa [show q = LegPair.inRight P Q ⟨(x, y), hxy.ne, hx.2.trans hy.2.symm⟩ from Subtype.ext e]
  · rw [hanti q (LegPair.inRight P Q ⟨(x, y), hxy.ne, hx.2.trans hy.2.symm⟩) (by rw [e]; rfl),
      h] at h1
    exact absurd h1 (by decide)

omit hP hQ hanti in
theorem mem_legs_pair {i : Fin n} (l : Fin ((P.s + 1) + (Q.s + 1))) :
    l ∈ (lineLegs P i).map (Fin.castAdd (Q.s + 1)) ∨
      l ∈ (lineLegs Q i).map (Fin.natAdd (P.s + 1)) ↔ pairCol P Q l = i := by
  induction l using Fin.addCases with
  | left a =>
    simp [pairCol, Fin.ext_iff, Fin.val_natAdd]
    constructor
    · rintro (⟨b, hb, e⟩ | ⟨b, -, e⟩)
      · obtain rfl : b = a := Fin.ext e
        exact hb
      · exact absurd e (by have := a.2; omega)
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  | right a =>
    simp [pairCol, Fin.ext_iff, Fin.val_natAdd]
    constructor
    · rintro (⟨b, -, e⟩ | ⟨b, hb, e⟩)
      · exact absurd e (by have := b.2; omega)
      · obtain rfl : b = a := Fin.ext (by omega)
        exact hb
    · exact fun h => Or.inr ⟨a, h, rfl⟩

omit hP hQ hanti in
theorem disjoint_legs_pair (i : Fin n) :
    List.Disjoint ((lineLegs P i).map (Fin.castAdd (Q.s + 1)))
      ((lineLegs Q i).map (Fin.natAdd (P.s + 1))) := by
  intro l h1 h2
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1
  obtain ⟨b, -, e⟩ := List.mem_map.1 h2
  have := congrArg Fin.val e
  simp at this
  omega

/-- **The class of two pieces one above the other is the product of their classes.** -/
theorem orderClass_pair :
    ((∀ q, IsAcross P Q q → σ q = 1) →
      orderClass (pairDiagram P Q) (pairCol P Q) σ =
        TangleSpace.of ℝ _ (TangleDiagram.stack P.diagram Q.diagram)) ∧
    ((∀ q, IsAcross P Q q → σ q = -1) →
      orderClass (pairDiagram P Q) (pairCol P Q) σ =
        TangleSpace.of ℝ _ (TangleDiagram.stack Q.diagram P.diagram)) := by
  rw [orderClass, dif_pos (isLegLinked_pairDiagram P Q)]
  constructor <;> intro hc
  · refine TangleSpace.of_iso ⟨finSumFinEquiv, finSumFinEquiv, rfl, fun i => ?_⟩
    change orderedLegs (pairCol P Q) σ i =
      ((lineLegs P i).map Sum.inl ++ (lineLegs Q i).map Sum.inr).map finSumFinEquiv
    simp only [List.map_append, List.map_map]
    refine orderedLegs_eq _ σ i _ ?_ (fun a => List.mem_append.trans (mem_legs_pair a)) ?_
    · exact ((P.diagram.legs_nodup i).map (Fin.castAdd_injective _ _)).append
        ((Q.diagram.legs_nodup i).map (Fin.natAdd_injective _ _)) (disjoint_legs_pair i)
    refine List.pairwise_append.2 ⟨pairwise_left hP hanti i, pairwise_right hQ hanti i, ?_⟩
    intro a ha b hb q
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
    refine ⟨fun e => hc q ⟨x, y, e⟩, fun e h => ?_⟩
    have hq : pairCol P Q (Fin.castAdd (Q.s + 1) x) = pairCol P Q (Fin.natAdd (P.s + 1) y) := by
      have := q.2.2
      rw [e] at this
      exact this.symm
    have := hanti ⟨(_, _), fun e' => q.2.1 (by rw [e]; exact e'.symm), hq⟩ q e
    rw [h, hc _ ⟨x, y, rfl⟩] at this
    exact absurd this (by decide)
  · refine TangleSpace.of_iso ⟨(Equiv.sumComm _ _).trans finSumFinEquiv,
      (Equiv.sumComm _ _).trans finSumFinEquiv, ?_, fun i => ?_⟩
    · change pairDiagram P Q = (Q.graph.sum P.graph).map _
      refine Eq.trans ?_ (congrArg (Diagram.map _) (sum_comm P.graph Q.graph)).symm
      refine Eq.trans ?_ (map_map _ _ _).symm
      refine (pairDiagram_eq P Q).trans ?_
      congr 1
      refine Equiv.ext fun z => ?_
      obtain ⟨z | z, rfl⟩ := (sumEquiv _ _ _ _).surjective z <;> rcases z with ⟨a, j⟩ | l <;> rfl
    change orderedLegs (pairCol P Q) σ i =
      ((lineLegs Q i).map Sum.inl ++ (lineLegs P i).map Sum.inr).map
        ((Equiv.sumComm _ _).trans finSumFinEquiv)
    simp only [List.map_append, List.map_map]
    refine orderedLegs_eq _ σ i _ ?_
      (fun a => List.mem_append.trans (or_comm.trans (mem_legs_pair a))) ?_
    · exact ((Q.diagram.legs_nodup i).map (Fin.natAdd_injective _ _)).append
        ((P.diagram.legs_nodup i).map (Fin.castAdd_injective _ _)) (disjoint_legs_pair i).symm
    refine List.pairwise_append.2 ⟨pairwise_right hQ hanti i, pairwise_left hP hanti i, ?_⟩
    intro b hb a ha q
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
    refine ⟨fun e => ?_, fun e h => ?_⟩
    · have hq : pairCol P Q (Fin.castAdd (Q.s + 1) x) = pairCol P Q (Fin.natAdd (P.s + 1) y) := by
        have := q.2.2
        rw [e] at this
        exact this.symm
      rw [hanti ⟨(_, _), fun e' => q.2.1 (by rw [e]; exact e'.symm), hq⟩ q e,
        hc _ ⟨x, y, rfl⟩, neg_neg]
    · rw [hc q ⟨x, y, e⟩] at h
      exact absurd h (by decide)

variable (φ : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

/-- The weight with the second piece above. -/
theorem pairWeight_of_above (hc : ∀ q, IsAcross P Q q → σ q = 1) :
    pairWeight P Q φ σ = (P.namingCount : ℝ) * Q.namingCount * φ (P.value * Q.value) := by
  rw [pairWeight, hP, hQ, one_mul, one_mul, orderWeight, (orderClass_pair hP hQ hanti).1 hc,
    of_stack_diagram, map_smul, smul_eq_mul]

/-- The weight with the first piece above. -/
theorem pairWeight_of_below (hc : ∀ q, IsAcross P Q q → σ q = -1) :
    pairWeight P Q φ σ = (P.namingCount : ℝ) * Q.namingCount * φ (Q.value * P.value) := by
  rw [pairWeight, hP, hQ, one_mul, one_mul, orderWeight, (orderClass_pair hP hQ hanti).2 hc,
    of_stack_diagram, map_smul, smul_eq_mul, mul_comm (Q.namingCount : ℝ)]

end Jacobi.Strands

end

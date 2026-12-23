/-
Half-edges in each component as many as its degree.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Relations
import Canon.Lemmas.Jacobi.DegreeOnePart

/-!
# Half-edges in each component as many as its degree

A component has an even number of vertices, twice its degree, so there are such families of
half-edges, and they have as many members as the degree of the graph.
-/

noncomputable section

namespace Jacobi

open Diagram

namespace Diagram

variable {V L : Type*} (Γ : Diagram V L)

/-- The component of a vertex. -/
def componentSetoid : Setoid (V ⊕ L) :=
  ⟨Γ.Linked, Linked.refl Γ, Linked.symm, Linked.trans⟩

/-- The number of vertices of a component is even. -/
theorem even_card_linked (a : V ⊕ L) : Even (Nat.card {b // Γ.Linked a b}) := by
  classical
  have := Γ.finite_vertices
  have := Γ.finite_legs
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  let P : HalfEdge V L → Prop := fun x => Γ.Linked a (vertexOf x)
  let τ : Equiv.Perm {x // P x} := Γ.pair.subtypePerm fun x =>
    ⟨fun h => h.trans (by have := Γ.linked_pair (Γ.pair x); rwa [Γ.pair_pair] at this),
      fun h => h.trans (Γ.linked_pair x)⟩
  have h2 : τ ^ 2 = 1 := by
    refine Equiv.ext fun x => Subtype.ext ?_
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact Γ.pair_pair x.1
  have hs : τ.support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x =>
    Equiv.Perm.mem_support.mpr fun h => Γ.pair_ne x.1 (congrArg Subtype.val h)
  have h := Equiv.Perm.two_dvd_card_support h2
  have e : {x // P x} ≃ {v // Γ.Linked a (Sum.inl v)} × Fin 3 ⊕ {l // Γ.Linked a (Sum.inr l)} :=
    (Equiv.subtypeSum (p := P)).trans (Equiv.sumCongr
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun v => Γ.Linked a (Sum.inl v))) (Equiv.refl _))
  rw [hs, Finset.card_univ, Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum,
    even_iff_two_dvd]
  omega

/-- There are half-edges that lie in each component as many times as its degree. -/
theorem exists_isSpreadByDegree : ∃ (n : ℕ) (c : Fin n → HalfEdge V L), Γ.IsSpreadByDegree c := by
  classical
  have := Γ.finite_vertices
  have := Γ.finite_legs
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  let r := Γ.componentSetoid
  let T := Σ q : Quotient r, Fin (Nat.card {b // Γ.Linked q.out b} / 2)
  choose h hh using exists_vertexOf_eq (V := V) (L := L)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => h (e i).1.out, fun a => ?_⟩
  have ha : Γ.Linked (Quotient.mk r a).out a := Quotient.exact (Quotient.out_eq (Quotient.mk r a))
  have e1 : {i // Γ.Linked a (vertexOf (h (e i).1.out))} ≃ {t : T // t.1 = Quotient.mk r a} :=
    e.subtypeEquiv fun i => by
      rw [hh]
      constructor
      · intro hl
        rw [← Quotient.out_eq (e i).1]
        exact Quotient.sound (Linked.symm hl)
      · intro hq
        rw [hq]
        exact ha.symm
  have e2 : Nat.card {b // Γ.Linked (Quotient.mk r a).out b} = Nat.card {b // Γ.Linked a b} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun b =>
      ⟨fun h => ha.symm.trans h, fun h => ha.trans h⟩)
  rw [Nat.card_congr (e1.trans (Equiv.sigmaSubtype (Quotient.mk r a))), Nat.card_eq_fintype_card,
    Fintype.card_fin, e2]
  exact Nat.two_mul_div_two_of_even (Γ.even_card_linked a)

variable {Γ} {n : ℕ} {c : Fin n → HalfEdge V L}

/-- In a union of components there are half as many of the half-edges as vertices. -/
theorem IsSpreadByDegree.two_mul_card (hc : Γ.IsSpreadByDegree c) {P : V ⊕ L → Prop}
    (hP : ∀ a b, Γ.Linked a b → P a → P b) :
    2 * Nat.card {i // P (vertexOf (c i))} = Nat.card {b // P b} := by
  classical
  have := Γ.finite_vertices
  have := Γ.finite_legs
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  let r := Γ.componentSetoid
  have e1 := Fintype.card_congr (Equiv.sigmaFiberEquiv fun i : {i // P (vertexOf (c i))} =>
    Quotient.mk r (vertexOf (c i.1)))
  have e2 := Fintype.card_congr (Equiv.sigmaFiberEquiv fun b : {b // P b} => Quotient.mk r b.1)
  rw [Fintype.card_sigma] at e1 e2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← e1, ← e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h a =>
    by_cases ha : P a
    · have h := hc a
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
      have key : ∀ b, Γ.Linked a b ↔ P b ∧ Quotient.mk r b = Quotient.mk r a := fun b =>
        ⟨fun h => ⟨hP a b h ha, Quotient.sound (Linked.symm h)⟩,
          fun h => Linked.symm (Quotient.exact h.2)⟩
      refine Eq.trans (congrArg (2 * ·) ?_) (h.trans ?_)
      · exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _
          fun i => Quotient.mk r (vertexOf (c i)) = Quotient.mk r a).trans
            (Equiv.subtypeEquivRight fun i => (key _).symm))
      · exact Fintype.card_congr ((Equiv.subtypeEquivRight key).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter _ fun b => Quotient.mk r b = Quotient.mk r a).symm)
    · have hn : ∀ b, P b → Quotient.mk r b ≠ Quotient.mk r a := fun b hb e =>
        ha (hP b a (Quotient.exact e) hb)
      have : IsEmpty {i : {i // P (vertexOf (c i))} //
          Quotient.mk r (vertexOf (c i.1)) = Quotient.mk r a} := ⟨fun i => hn _ i.1.2 i.2⟩
      have : IsEmpty {b : {b // P b} // Quotient.mk r b.1 = Quotient.mk r a} :=
        ⟨fun b => hn _ b.1.2 b.2⟩
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero, mul_zero]

/-- The number of the half-edges is half the number of all vertices. -/
theorem IsSpreadByDegree.two_mul (hc : Γ.IsSpreadByDegree c) : 2 * n = Nat.card (V ⊕ L) := by
  have h := hc.two_mul_card (P := fun _ => True) fun _ _ _ _ => trivial
  rwa [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_fin,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at h

/-- Another graph with the same components. -/
theorem IsSpreadByDegree.transfer {W M : Type*} {Γ' : Diagram W M} {c' : Fin n → HalfEdge W M}
    (hc : Γ.IsSpreadByDegree c) (t : V ⊕ L ≃ W ⊕ M)
    (ht : ∀ a b, Γ'.Linked (t a) (t b) ↔ Γ.Linked a b)
    (hc' : ∀ i, Γ'.Linked (t (vertexOf (c i))) (vertexOf (c' i))) : Γ'.IsSpreadByDegree c' := by
  intro a
  obtain ⟨a, rfl⟩ := t.surjective a
  refine Eq.trans (congrArg (2 * ·) ?_) ((hc a).trans ?_)
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun h => (ht _ _).mp (h.trans (hc' i).symm), fun h => ((ht _ _).mpr h).trans (hc' i)⟩
  · exact Nat.card_congr (t.subtypeEquiv fun b => (ht a b).symm)

end Diagram

end Jacobi

end

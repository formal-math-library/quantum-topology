import Canon.Lemmas.Jacobi.Unfuse

/-!
# Chord diagrams span each degree

Taking a trivalent vertex off the skeleton removes one trivalent vertex and adds one leg, so it
keeps the degree. Hence the reduction of a diagram on a skeleton to diagrams without trivalent
vertices, by the STU relations, stays in one degree: the class of a diagram of degree `n` is a
combination of classes of chord diagrams of degree `n`
(`Jacobi.TangleSpace.of_mem_span_isEmpty_degree`).
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- Taking a trivalent vertex off the skeleton keeps the degree. -/
theorem degree_unfuse (D : TangleDiagram S) {p : D.L} {v : D.V}
    (hpv : D.graph.pair (Sum.inr p) = Sum.inl (v, 0)) :
    (D.unfuse p v hpv).degree = D.degree := by
  have hV : Fintype.card {u : D.V // u ≠ v} + 1 = Fintype.card D.V := by
    have hpos : 0 < Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hL : Fintype.card (Option D.L) = Fintype.card D.L + 1 := Fintype.card_option
  have h : (D.unfuse p v hpv).degree
      = (Fintype.card {u : D.V // u ≠ v} + Fintype.card (Option D.L)) / 2 := rfl
  rw [h, hL]
  unfold degree
  omega

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- On a skeleton, the class of a diagram is a combination of classes of diagrams without
trivalent vertices of the same degree. -/
theorem of_mem_span_isEmpty_degree
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram S) :
    of k κ D ∈ Submodule.span k
      {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ E.degree = D.degree ∧ x = of k κ E} := by
  have key : ∀ (n : ℕ) (D : TangleDiagram S), Fintype.card D.V = n →
      of k κ D ∈ Submodule.span k
        {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ E.degree = D.degree ∧ x = of k κ E} := by
    intro n
    induction n with
    | zero =>
      intro D hD
      exact Submodule.subset_span ⟨D, Fintype.card_eq_zero_iff.mp hD, rfl, rfl⟩
    | succ n ih =>
      intro D hD
      have hne : Nonempty D.V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨p, w, i, hp⟩ := D.exists_leg_pair_inl hne.some
      have step : ∀ (D : TangleDiagram S), Fintype.card D.V = n + 1 → ∀ (p : D.L) (w : D.V),
          D.graph.pair (Sum.inr p) = Sum.inl (w, 0) →
          of k κ D ∈ Submodule.span k
            {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ E.degree = D.degree ∧ x = of k κ E} := by
        intro D hD p w hp
        have hcard : Fintype.card {u : D.V // u ≠ w} = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hD]
          rfl
        have h1 := ih (D.unfuse p w hp) hcard
        have h2 := ih ((D.unfuse p w hp).permLegs (Equiv.swap (some p) none)) hcard
        have e : ((D.unfuse p w hp).permLegs (Equiv.swap (some p) none)).degree = D.degree :=
          D.degree_unfuse hp
        rw [D.degree_unfuse hp] at h1
        rw [e] at h2
        rw [of_eq_of_unfuse_sub hκ D hp]
        exact Submodule.sub_mem _ h1 h2
      by_cases hi : i = 0
      · subst hi
        exact step D hD p w hp
      · have hsw : (D.swapSlots w 0 i).graph.pair (Sum.inr p) = Sum.inl (w, 0) := by
          change (D.graph.conj (Equiv.swap (Sum.inl (w, 0)) (Sum.inl (w, i)))).pair (Sum.inr p) = _
          rw [Diagram.map_pair, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne (x := Sum.inr p) (by simp) (by simp), hp,
            Equiv.swap_apply_right]
          rfl
        have h : of k κ (D.swapSlots w 0 i) ∈ Submodule.span k
            {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ E.degree = D.degree ∧ x = of k κ E} :=
          step (D.swapSlots w 0 i) hD p w hsw
        rw [of_swapSlots D w (Ne.symm hi)] at h
        simpa using Submodule.neg_mem _ h
  exact key _ D rfl

end TangleSpace

end Jacobi

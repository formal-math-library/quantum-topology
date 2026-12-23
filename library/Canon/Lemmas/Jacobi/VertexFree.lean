import Canon.Lemmas.Jacobi.TangleSpace

/-!
# A linear functional that sees the diagrams without trivalent vertices

None of the relations AS, IHX, STU and the link relations involves a diagram without trivalent
vertices together with other diagrams in a way that a count of such diagrams would notice. This
gives, for every number `n`, a linear functional on each space of Jacobi diagrams that is `1` on
the diagrams with no trivalent vertex and `n` legs and `0` on all other diagrams. It shows that
such diagrams are not zero, and it separates them from diagrams with trivalent vertices.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The linear functional on the space of diagrams whose value on a diagram is `1` if the
diagram has no trivalent vertex and exactly `n` legs, and `0` otherwise. -/
def vertexFree (n : ℕ) : TangleSpace k κ →ₗ[k] k :=
  lift (fun D => if Fintype.card D.V = 0 ∧ Fintype.card D.L = n then 1 else 0)
    (fun D E h => by
      obtain ⟨f, g, -, -⟩ := h
      rw [Fintype.card_congr f, Fintype.card_congr g])
    (fun D v i j _ => by
      have hv : Fintype.card D.V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      have hv' : Fintype.card (D.swapSlots v i j).V ≠ 0 := hv
      rw [if_neg (fun h => hv h.1), if_neg (fun h => hv' h.1), neg_zero])
    (fun D v w hD _ => by
      have hv : Fintype.card D.V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      have h1 : Fintype.card (D.ihxSwap v w 1 hD (by decide)).V ≠ 0 := hv
      have h2 : Fintype.card (D.ihxSwap v w 2 hD (by decide)).V ≠ 0 := hv
      rw [if_neg (fun h => hv h.1), if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1), add_zero])
    (fun D s l₁ l₂ p q hpq _ _ => by
      have hv : Fintype.card (D.fuse p q hpq).V ≠ 0 :=
        (Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩).ne'
      have e : (if Fintype.card (D.permLegs (Equiv.swap p q)).V = 0 ∧
          Fintype.card (D.permLegs (Equiv.swap p q)).L = n then (1 : k) else 0)
          = if Fintype.card D.V = 0 ∧ Fintype.card D.L = n then 1 else 0 := rfl
      rw [if_neg (fun h => hv h.1), e, sub_self])
    (fun D s ℓ _ _ => by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hv : Fintype.card (D.fuse v.1 ℓ v.2).V ≠ 0 :=
        (Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩).ne'
      by_cases hm : v.1 ∈ D.legs s
      · rw [if_pos hm, if_neg (fun h => hv h.1)]
      · rw [if_neg hm])

/-- The value of the functional on the class of a diagram. -/
theorem vertexFree_of (n : ℕ) (D : TangleDiagram S) :
    vertexFree k κ n (of k κ D)
      = if Fintype.card D.V = 0 ∧ Fintype.card D.L = n then 1 else 0 :=
  lift_of _ _ _ _ _ _ D

/-- Over a non-trivial ring, the class of a diagram without trivalent vertices is not zero. -/
theorem of_ne_zero_of_card_eq_zero [Nontrivial k] (D : TangleDiagram S)
    (hD : Fintype.card D.V = 0) : of k κ D ≠ 0 := by
  intro h
  have h1 := vertexFree_of k κ (Fintype.card D.L) D
  rw [h, map_zero, if_pos ⟨hD, rfl⟩] at h1
  exact zero_ne_one h1

end TangleSpace

end Jacobi

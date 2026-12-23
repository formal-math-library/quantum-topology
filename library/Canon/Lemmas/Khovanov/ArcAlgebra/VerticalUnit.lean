/-
The right action on the vertical flat tangle.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule

/-!
# The right action on the vertical flat tangle

The contraction at the bottom line of the vertical flat tangle has the unit of the arc algebra as
left unit, and so it is the product of the arc algebra.

## Main results

* `KhovanovArc.rightMul_vertical`: the two contractions of the vertical flat tangle agree.
-/

noncomputable section

open TangleB Finset EdgeProduct
open scoped Classical

namespace KhovanovArc

variable {m : ℕ}

/-- The unit of the arc algebra acts trivially from the left through the right contraction, on
matrices. -/
theorem rightSurfaceCoeff_vertical_self (a c : Matching m)
    (ℓ ℓ' : Circle (vertical m) (verticalState m) a c → Bool) :
    rightSurfaceCoeff (vertical m) (verticalState m) a c c (fun _ => false) ℓ ℓ' =
      if ℓ = ℓ' then 1 else 0 := by
  obtain ⟨S⟩ := nonempty_rightPresentation (D := vertical m) (verticalState m) a c c
  refine (surfaceCoeff_eq_ite S (bijective_pieceOfSecond fun p q h => ?bij)
    (fun x => ?inp)
    (card_div_two_le c (F := fun j => Quotient.mk (pieceSetoid (vertical m)
      (closing (vertical m) (verticalState m) c c) (closing (vertical m) (verticalState m) a c))
      (Sum.inl (Sum.inr (Sum.inl j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
      (.rel _ _ (.inl (.inr (by rfl)))))) _ fun j => ?top) ℓ ℓ').trans (by congr)
  case bij =>
    rcases p with (p | p | p) | p <;> rcases q with (q | q | q) | q <;>
      first
        | exact p.1.elim0 | exact q.1.elim0 | exact p.elim0 | exact q.elim0 | skip
    all_goals rcases h with h | h
    all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at h
    all_goals subst h
    all_goals first
      | exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      | exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      | exact Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inr p))) _
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inr (c.partner p)))) _
            (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  case inp =>
    refine Quotient.inductionOn x fun p => ?_
    rcases p with (p | p | p) | p
    · exact p.1.elim0
    · rfl
    · exact Quotient.sound (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))
    · exact p.elim0
  case top => exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))

/-- A summand of the unit is a left unit of the right contraction of the vertical flat tangle. -/
theorem rightCoeff_vertical_unit (u w : Generator (vertical m) (verticalState m)) :
    rightCoeff (vertical m) (verticalState m) ⟨(u.1.2, u.1.2), fun _ => false⟩ u w =
      if u = w then 1 else 0 := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := u
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  by_cases hw : a' = a ∧ c' = c
  · obtain ⟨rfl, rfl⟩ := hw
    refine (rightCoeff_self (vertical m) (verticalState m) a' c' c' (fun _ => false) ℓ ℓ').trans
      ((rightSurfaceCoeff_vertical_self a' c' ℓ ℓ').trans ?_)
    by_cases h : ℓ = ℓ'
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg h).trans (if_neg fun e => h (eq_of_heq (Sigma.mk.inj e).2)).symm
  · refine (rightCoeff_of_outer_ne _ _ _ _ _ hw).trans (if_neg fun e => hw ?_).symm
    have e' := congrArg Sigma.fst e
    exact ⟨(Prod.ext_iff.1 e').1.symm, (Prod.ext_iff.1 e').2.symm⟩

/-- The unit of the arc algebra is a left unit of the right contraction. -/
theorem rightMul_vertical_unitVector (v : Generator (vertical m) (verticalState m) → ℤ) :
    rightMul (vertical m) (verticalState m) (unitVector m) v = v := by
  funext w
  rw [rightMul, bilinearOfCoeff_apply, Finset.sum_comm]
  have key : ∀ u : Generator (vertical m) (verticalState m),
      ∑ h, unitVector m h * v u * rightCoeff (vertical m) (verticalState m) h u w =
        v u * if u = w then 1 else 0 := by
    intro u
    refine (Fintype.sum_eq_single
      (⟨(u.1.2, u.1.2), fun _ => false⟩ : Generator _ _) fun h hh => ?_).trans ?_
    · by_cases hu : h.1.1 = h.1.2 ∧ ∀ C, h.2 C = false
      · refine mul_eq_zero_of_right _ (rightCoeff_of_ne _ _ _ _ _ fun e => hh ?_)
        obtain ⟨⟨c₁, c₂⟩, ℓ₁⟩ := h
        obtain ⟨⟨a, c⟩, ℓ⟩ := u
        obtain rfl : c₁ = c₂ := hu.1
        obtain rfl : c = c₁ := e
        obtain rfl : ℓ₁ = fun _ => false := funext hu.2
        rfl
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (if_neg hu) _) _
    · refine (congrArg (fun z => _ * z) (rightCoeff_vertical_unit _ _)).trans (congrArg (· * _) ?_)
      exact (congrArg (· * _) (if_pos ⟨rfl, fun _ => rfl⟩)).trans (one_mul _)
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- On the vertical flat tangle the right contraction is the product of the arc algebra. -/
theorem rightMul_vertical (v w : Generator (vertical m) (verticalState m) → ℤ) :
    rightMul (vertical m) (verticalState m) v w = leftMul (vertical m) (verticalState m) v w := by
  refine Eq.trans ?_ (congrArg _ (rightMul_vertical_unitVector w))
  exact ((congrArg (fun z => rightMul (vertical m) (verticalState m) z w)
    (leftMul_vertical_unitVector v)).symm.trans
      (leftMul_rightMul (vertical m) (verticalState m) v (unitVector m) w).symm)

end KhovanovArc

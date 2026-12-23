import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.OrderSign
import Canon.Published2.KoszulSign

/-!
# Koszul signs of two orders of homogeneous elements

The proofs compare two orders of finitely many homogeneous elements, given by the places of the
elements in two linearly ordered sets, and `Canon.FiniteType.orderSign` is the product of the signs
of the pairs that are ordered differently.  It is the official Koszul sign of the permutation that
sends the place of an element in the first order to its place in the second one.

## Main result

* `Published2.Links.KoszulSign.orderSign_eq_permSign`
-/

open Function

namespace Published2.Links.KoszulSign

variable {R : Type*} [CommRing R] {α β γ : Type*} [Fintype α] [LinearOrder β] [LinearOrder γ]

/-- The sign of a pair of elements with integral degrees. -/
theorem koszulSign_intCast (i j : ℤ) :
    Canon.FiniteType.koszulSign R i j = (((i * j).negOnePow : ℤ) : R) := by
  rcases Int.even_or_odd i with hi | hi <;> rcases Int.even_or_odd j with hj | hj
  all_goals
    simp [Canon.FiniteType.koszulSign, ZMod.intCast_eq_zero_iff_even.2,
      ZMod.intCast_eq_one_iff_odd.2, hi, hj, Int.negOnePow_even, Int.negOnePow_odd, ZMod.val_one]

/-- **Koszul signs.**  For any two orders of finitely many homogeneous elements of the degrees `d`,
in which the element `x` has the places `π x` and `π' x`, the sign of the proofs for the parities of
the degrees is the official Koszul sign of the permutation of the places. -/
theorem orderSign_eq_permSign {π : α → β} {π' : α → γ} (hπ : Injective π) (hπ' : Injective π')
    (d : α → ℤ) : Canon.FiniteType.orderSign R π π' (fun x => (d x : ZMod 2)) =
      ((Published2.KoszulSign.permSign
        ((Equiv.ofInjective π hπ).symm.trans (Equiv.ofInjective π' hπ'))
        (d ∘ (Equiv.ofInjective π hπ).symm) : ℤ) : R) := by
  rw [Published2.KoszulSign.permSign, Canon.FiniteType.orderSign,
    ← (Equiv.ofInjective π hπ).prod_comp]
  simp only [← (Equiv.ofInjective π hπ).prod_comp (M := ℤˣ)]
  simp only [Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply, koszulSign_intCast]
  by_cases h : π x < π y ∧ π' y < π' x
  · rw [if_pos h, if_pos (by exact h)]
  · rw [if_neg h, if_neg (by exact h), Units.val_one, Int.cast_one]

end Published2.Links.KoszulSign

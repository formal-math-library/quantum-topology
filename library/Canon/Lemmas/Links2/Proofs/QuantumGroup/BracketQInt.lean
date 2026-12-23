/-
The quantum integers in the bracket variable of the proofs are the official balanced ones.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.Other.Proofs.KnotPolynomial.ColoredJones

/-!
# Quantum integers in the variable of the Kauffman bracket

The quantum integer `Canon.bracketQInt n` of the proofs, a Laurent polynomial in the variable `A`
of the Kauffman bracket, is the official balanced integer `balancedInt` at the unit `A²`.

## Main statements

* `Published2.Links.QuantumInteger.bracketQInt_eq_balancedInt`: the two quantum integers agree.
-/

noncomputable section

open LaurentPolynomial

namespace Published2.Links.QuantumInteger

/-- The quantum integer of the proofs at any unit is the official balanced integer. -/
theorem qInt_eq_balancedInt {R : Type*} [CommRing R] (v : Rˣ) (n : ℤ) :
    Canon.qInt v n = balancedInt v n := by
  rw [Canon.qInt, balancedInt]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [if_neg h.not_ge, Int.sign_eq_neg_one_of_neg h]
    simp [Canon.qNat]
  · simp [Canon.qNat]
  · rw [if_pos h.le, Int.sign_eq_one_of_pos h]
    simp [Canon.qNat]

/-- The quantum integer `[n] = (A^(2n) - A^(-2n)) / (A² - A⁻²)` of the proofs is the official
balanced integer at `v = A²`, for every integer `n`. -/
theorem bracketQInt_eq_balancedInt (n : ℤ) :
    Canon.bracketQInt n = balancedInt (isUnit_T (R := ℤ) 2).unit n :=
  qInt_eq_balancedInt _ n

end Published2.Links.QuantumInteger

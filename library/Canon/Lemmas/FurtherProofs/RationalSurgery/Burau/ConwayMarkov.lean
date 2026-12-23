/-
The Alexander and Conway polynomials of closed braids are Markov functions.
-/
import Canon.Lemmas.Burau.Markov
import Canon.Lemmas.Burau.Rep
import Mathlib.RingTheory.LocalRing.Defs

/-!
# The Alexander and Conway polynomials of closed braids are Markov functions

The Alexander polynomial `Burau.alexander` and the Conway polynomial `Burau.conwayPolynomial`
of the closure of a braid do not change when the braid is conjugated or stabilised, positively
or negatively.  With the skein relation `Burau.conwayPolynomial_mul_σ_mul_sub` and the value
`Burau.conwayPolynomial_one_strand` this makes the Conway polynomial the Markov function with
Conway's skein relation.
-/

open LaurentPolynomial

namespace FurtherProofs.RationalSurgery.Burau

open _root_.Burau

variable {m n : ℕ}

/-- A positive stabilisation does not change the Alexander polynomial of a closed braid. -/
theorem alexander_stab (γ : Braid.BraidGroup (n + 1)) :
    alexander (Braid.BraidGroup.inclSucc (n + 1) γ *
      Braid.BraidGroup.σ (n := n + 2) (Fin.last n)) = alexander γ := by
  rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ,
    Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ]
  have h : (((n + 2 - 1 : ℕ) : ℤ) -
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) + 1)) =
      ((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) := by
    push_cast [Nat.add_sub_cancel]
    ring
  rw [h]

end FurtherProofs.RationalSurgery.Burau

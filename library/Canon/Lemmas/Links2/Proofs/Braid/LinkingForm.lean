import Canon.Lemmas.Links2.Proofs.Braid.CrossingCount
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AbelianLinking

/-!
# The linking form of a braid

In the proofs `Canon.FiniteType.StrandBlocks.linkingForm` collects half the signed crossings of each
pair of strands of a braid as a linear polynomial.

## Main statements

* `Published2.Links.BraidLinking.linkingForm_eq`: its coefficients are the linking numbers of the
  strands, half the official crossing counts.
-/

namespace Published2.Links.BraidLinking

open MvPolynomial

variable {n : ℕ}

/-- **The linking form of a braid.**  The linear form of the proofs, with coefficients in a ring `R`
over the rational numbers, is the sum of the variables of the pairs of strands, each with the
linking number of its pair, that is half the signed number of the crossings of the two strands. -/
theorem linkingForm_eq (R : Type*) [CommRing R] [Algebra ℚ R] (β : Canon.BraidGroup n) :
    Canon.FiniteType.StrandBlocks.linkingForm R β = ∑ z : Sym2 (Fin n),
      C (algebraMap ℚ R (Export.crossingCount ((Bridge.Braid.groupEquiv n).symm β) id z / 2)) *
        X z := by
  simp only [Canon.FiniteType.StrandBlocks.linkingForm, smul_eq_C_mul,
    CrossingCount.crossingCount_eq]

end Published2.Links.BraidLinking

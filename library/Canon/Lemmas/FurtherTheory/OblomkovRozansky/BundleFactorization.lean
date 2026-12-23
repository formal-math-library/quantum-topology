import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FixedSections
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BundleObject

/-!
# Constant sections

A vector that the torus fixes gives a constant section of a factorization of zero on the triples
`(X, Y, v)`.

## Main definitions

* `FurtherTheory.constantForm`: the section.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- The constant section of a vector that the torus fixes. -/
def constantForm {P : MixedFactorization (freeTripleSpace n) fun _ => 0} (u : P.carrier)
    (hu : ∀ t, P.rep (strongIncl Unit n 1 ((), t, 1)) u = u) : torusForms P :=
  ⟨Forms.single ∅ fun _ => u, const_mem_cochains u, fun t => by
    funext T z
    rw [formRep, Pi.smul_apply, mapRep_apply]
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, hu, monomialWeight, Finset.prod_empty]
      exact one_smul ℂ u
    · rw [Forms.single_apply_ne hT, Pi.zero_apply, map_zero, smul_zero, Pi.zero_apply]⟩

end FurtherTheory

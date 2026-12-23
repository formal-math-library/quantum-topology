import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Derivation
import Canon.Published2.TangentialDerivation

/-!
# The derivation of series given by a tangential derivation

A tangential derivation `u` with tuple `(a₁, …, aₙ)` acts on all noncommutative formal series as the
derivation with `u(xₖ) = [xₖ, aₖ]`.  The action of the proofs is the official one.

## Main result

* `Published2.Links.KashiwaraVergne.conj_toEnd_eq_derivation`
-/

namespace Published2.Links.KashiwaraVergne

variable {K : Type*} [Field K] {n : ℕ}

/-- **The actions on series agree.**  The isomorphism of the algebras of series conjugates the
operator of a tangential derivation in the proofs into the official derivation of its tuple. -/
theorem conj_toEnd_eq_derivation (u : Canon.TangentialDerivation K n) :
    (seriesEquiv K (Fin n)).toLinearEquiv.conj u.toEnd =
      TangentialDerivation.derivation K n (tderEquiv u) :=
  conj_toEnd u

end Published2.Links.KashiwaraVergne

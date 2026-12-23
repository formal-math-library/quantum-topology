import Canon.Lemmas.RingTheory.DerivationPairing
import Canon.Published3.Hopf.DerivationPairing

/-!
# The pairing of polynomials with the enveloping algebra of a Lie algebra of derivations

A Lie algebra that acts on a polynomial ring by derivations has a pairing of its enveloping algebra
with the polynomials, the constant term of the result. This is the official pairing at the origin.

## Main result

* `Published3.Links.DerivationPairing.pairing_eq`
-/

open MvPolynomial

namespace Published3.Links.DerivationPairing

variable {K σ L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- **The pairing** of polynomials with the enveloping algebra is the official one for the value at
the origin. -/
theorem pairing_eq (ρ : L →ₗ⁅K⁆ Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    DerivationPairing.pairing ρ = (derivationPairing ρ (aeval 0)).flip :=
  LinearMap.ext₂ fun f u => (aeval_zero (DerivationPairing.toEnd ρ u f)).symm

end Published3.Links.DerivationPairing

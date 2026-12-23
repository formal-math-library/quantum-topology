import Canon.Lemmas.Skein.QuantumTorusLeading
import Canon.Published2.QuantumTorus.DegreeFiltration

/-!
# The degree filtration of a quantum torus

The proofs about leading terms in a quantum torus filter it by a degree of the monomials. This is
the official degree filtration.

## Main results

* `degreeLE_eq_degreeFiltration`.
-/

namespace Published2.Links.QuantumTorus

/-- For every quantum torus, every degree and every integer `m`, the elements of degree at most `m`
are the same in the proofs and in the official definition. -/
theorem degreeLE_eq_degreeFiltration {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]
    (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (ℓ : Λ →+ ℤ) (m : ℤ) :
    Skein.QuantumTorus.degreeLE (R := R) q ω ℓ m = QuantumTorus.degreeFiltration q ω ℓ m :=
  rfl

end Published2.Links.QuantumTorus

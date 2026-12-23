import Canon.Lemmas.LinearAlgebra.CapelliTrace
import Canon.Published.PolynomialIdentity.Capelli

/-!
# The Capelli polynomial as an alternating map

The Capelli polynomial `∑ σ, sign σ • y₀ x_{σ 1} y₁ ⋯ x_{σ m} y_m` is an alternating map in the `x`.
It is written `capelliMap K y₀ y`, with the first of the fixed elements apart from the others, and
`Published.PolynomialIdentity.capelliMap K y`, with one sequence of fixed elements. Here the two are
identified.

## Main results

* `Published.Links.CapelliPolynomial.capelliMap_eq`: the alternating maps agree.
* `Published.Links.CapelliPolynomial.capelliMap_eq_tail`: the same for one sequence of elements.
-/

namespace Published.Links.CapelliPolynomial

variable (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}

/-- **The Capelli polynomials agree.** For all elements `y₀` and `y` of an algebra, the alternating
map `capelliMap` is `Published.PolynomialIdentity.capelliMap` of the sequence `y₀, y 0, y 1, …`. -/
theorem capelliMap_eq (y₀ : A) (y : Fin m → A) :
    capelliMap K y₀ y = PolynomialIdentity.capelliMap K (Fin.cons y₀ y : Fin (m + 1) → A) :=
  rfl

/-- For one sequence `y` of elements, the alternating map
`Published.PolynomialIdentity.capelliMap` is `capelliMap` of its first element and the others. -/
theorem capelliMap_eq_tail (y : Fin (m + 1) → A) :
    PolynomialIdentity.capelliMap K y = capelliMap K (y 0) (Fin.tail y) :=
  rfl

end Published.Links.CapelliPolynomial

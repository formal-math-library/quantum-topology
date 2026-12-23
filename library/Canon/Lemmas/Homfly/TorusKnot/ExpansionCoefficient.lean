/-
The expansion coefficients of the connected invariants.
-/
import Canon.Lemmas.Homfly.TorusKnot.Insertion

/-!
# Expansion coefficients

`expansionCoeff f l lam g m K` is `l^(m + ∑ K)` times the coefficient of the coupling in genus `g`
of the cumulant extended to all exponents, evaluated by `evalScaled l lam`, and
`insertionCoeff f l lam g m K` that of the part of degree `1` of the connected insertion.

## Main definitions

* `Homfly.TorusKnot.genusCoeff`, `Homfly.TorusKnot.expansionCoeff`,
  `Homfly.TorusKnot.insertionCoeff`.
-/

noncomputable section

namespace Homfly.TorusKnot

/-- The sum of the exponents. -/
def exponentSum (K : List ℕ+) : ℤ :=
  (K.map fun k => ((k : ℕ) : ℤ)).sum

/-- The coefficient of genus `g` of a symmetric function with `K` further exponents, evaluated and
scaled by `l^(m + ∑ K)`. -/
def genusCoeff (l : ℂˣ) (lam : ℂ) (g : ℕ) (m : ℤ) (K : List ℕ+)
    (H : MvPolynomial ℕ (LaurentSeries ℂ)) : ℂ :=
  (l : ℂ) ^ (m + exponentSum K) * (evalScaled l lam H).coeff (2 * (g : ℤ) - 1 + K.length)

/-- The coefficient `c g m K` of the expansion. -/
def expansionCoeff (f : ℂ) (l : ℂˣ) (lam : ℂ) (g : ℕ) (m : ℤ) (K : List ℕ+) : ℂ :=
  genusCoeff l lam g m K (fullCumulant f m K)

/-- The coefficient of the inserted logarithm. -/
def insertionCoeff (f : ℂ) (l : ℂˣ) (lam : ℂ) (g : ℕ) (m : ℤ) (K : List ℕ+) : ℂ :=
  genusCoeff l lam g m K (uPart 1 (connShifted f m K))

end Homfly.TorusKnot

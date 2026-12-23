import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Canon.Published.FormalSeries.WordCoefficient

/-!
# Coefficients of words in noncommutative series in two versions

The coefficient of a word in a formal power series in noncommuting variables is a linear functional
of the series. The library has it as `FreeAlgebra.wordCoeffL`, over commutative rings, and as
`Published.FormalSeries.wordCoeff`, over commutative semirings.

## Main results

* `Published.Links.FormalSeries.wordCoeffL_eq`: the two functionals are equal.
-/

namespace Published.Links.FormalSeries

/-- The coefficient `FreeAlgebra.wordCoeffL` of a word in a series over a commutative ring is the
coefficient `Published.FormalSeries.wordCoeff`: the two linear functionals on the series are equal,
for every word. -/
theorem wordCoeffL_eq (R : Type*) [CommRing R] {X : Type*} (w : FreeMonoid X) :
    FreeAlgebra.wordCoeffL R w = Published.FormalSeries.wordCoeff R w :=
  rfl

end Published.Links.FormalSeries

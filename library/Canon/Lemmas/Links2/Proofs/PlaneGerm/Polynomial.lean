/-
Convergent series in one variable inside those in two, and polynomials over them.
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Weierstrass
import Canon.Published2.ConvergentSeries

/-!
# Series in `x` and polynomials in `y` over them

For the Weierstrass preparation theorem the proofs on germs of plane curves use the convergent
series in which `y` does not occur, and the polynomials in `y` over them.  These are the official
notions.

## Main results

* `Published2.Links.PlaneGerm.xSeries_eq`: the series in `x`.
* `Published2.Links.PlaneGerm.toSeries_eq`: the polynomials in `y` as series.
-/

namespace Published2.Links.PlaneGerm

open SkeinStructure.PlaneGerm (xSeries toSeries)
open Published2.ConvergentSeries

/-- **The series in which `y` does not occur** are the same subalgebra of the convergent series in
two variables. -/
theorem xSeries_eq : xSeries = seriesInX :=
  rfl

/-- **Polynomials in `y` as series** are the same map, on all polynomials whose coefficients are
convergent series in `x`. -/
theorem toSeries_eq (p : Polynomial seriesInX) : toSeries p = polynomialInY p :=
  rfl

end Published2.Links.PlaneGerm

/-
The Adams operations on polynomials and series in power sums.
-/
import Canon.Lemmas.LMOV.Assembly.Stretch
import Canon.Published2.Plethystic.AdamsOperation

/-!
# The Adams operations on polynomials and series in power sums

The operations `ψ_d` of the proofs, on polynomials and on series in the power sums of several
families with coefficients in the field of the Homfly invariants, are the official Adams operations.

## Main results

* `Published2.Links.Plethystic.stretchSeries_eq`: the operations on series.
* `Published2.Links.Plethystic.stretchPoly_eq`: the operations on polynomials.
-/

open Homfly

namespace Published2.Links.Plethystic

variable {k : ℕ}

/-- **The operations on series agree**, for all `d ≥ 1`. -/
theorem stretchSeries_eq (d : ℕ+) :
    LMOV.Assembly.stretchSeries (k := k) d =
      Published2.Plethystic.adamsOperation d :=
  rfl

/-- **The operations on polynomials agree**: for all `d ≥ 1` the operation of the proofs is the
restriction of the official one to the polynomials in the power sums. -/
theorem stretchPoly_eq (d : ℕ+) (p : MvPolynomial (Fin k × ℕ) AQField) :
    (LMOV.Assembly.stretchPoly d p : MvPowerSeries (Fin k × ℕ) AQField) =
      Published2.Plethystic.adamsOperation d p := by
  rw [← stretchSeries_eq, LMOV.Assembly.stretchSeries_coe]

end Published2.Links.Plethystic

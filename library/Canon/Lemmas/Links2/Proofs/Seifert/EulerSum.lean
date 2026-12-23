/-
The Euler number in the leading term of the invariants of a Seifert manifold.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Published3.Seifert.EulerNumber

/-!
# The Euler number of a Seifert manifold with three exceptional fibres

The formula for the leading term on a Seifert manifold with the three pairs `(p i, q i)` contains
the number `Gauge.SeifertLeadingTerm.eulerSum p q`, the sum of the `q i / p i`.  It is the opposite
of the Euler number `Published3.Seifert.symbolEulerNumber` of the Seifert invariants with these
pairs and `b = 0`, for every orientability and genus of the base.

## Main results

* `Published2.Links.Seifert.eulerSum_eq_neg_eulerNumber`: the two numbers are opposite.
-/

namespace Published2.Links.Seifert

/-- **Euler numbers.**  The sum of the quotients `q i / p i` is the opposite of the Euler number of
the Seifert invariants with the pairs `(p i, q i)` and `b = 0`. -/
theorem eulerSum_eq_neg_eulerNumber (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) {I : Manifold3.SeifertSymbol}
    (hb : I.b = 0) (hI : I.pairs = {(p 0, q 0), (p 1, q 1), (p 2, q 2)}) :
    Gauge.SeifertLeadingTerm.eulerSum p q = -Published3.Seifert.symbolEulerNumber I := by
  simp [Gauge.SeifertLeadingTerm.eulerSum, Published3.Seifert.symbolEulerNumber, hb, hI,
    Fin.sum_univ_three, add_assoc]

end Published2.Links.Seifert

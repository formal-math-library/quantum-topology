import Canon.Lemmas.CubicCode.Curve
import Canon.Published.CubicCode.SyndromeIdeal

/-!
# The syndrome ideal of the cubic code

The two syndrome polynomials of Haah's cubic code are the values of the family
`Published.CubicCode.syndromePolynomial` and, one by one, `CubicCode.syndromePoly₁` and
`CubicCode.syndromePoly₂`. The ideals `Published.CubicCode.syndromeIdeal` and
`CubicCode.syndromeIdeal` that they generate are the same.

## Main results

* `Published.Links.CubicCode.syndromePoly₁_eq`, `Published.Links.CubicCode.syndromePoly₂_eq`: the
  polynomials.
* `Published.Links.CubicCode.syndromeIdeal_eq`: the ideal.
-/

namespace Published.Links.CubicCode

/-- The syndrome polynomial `CubicCode.syndromePoly₁` of the first qubit is the value at `0` of
`Published.CubicCode.syndromePolynomial`. -/
theorem syndromePoly₁_eq :
    _root_.CubicCode.syndromePoly₁ = Published.CubicCode.syndromePolynomial 0 :=
  rfl

/-- The syndrome polynomial `CubicCode.syndromePoly₂` of the second qubit is the value at `1` of
`Published.CubicCode.syndromePolynomial`. -/
theorem syndromePoly₂_eq :
    _root_.CubicCode.syndromePoly₂ = Published.CubicCode.syndromePolynomial 1 :=
  rfl

/-- The ideals `CubicCode.syndromeIdeal` and `Published.CubicCode.syndromeIdeal` of the cubic code
are equal. -/
theorem syndromeIdeal_eq :
    _root_.CubicCode.syndromeIdeal = Published.CubicCode.syndromeIdeal := by
  rw [_root_.CubicCode.syndromeIdeal, Published.CubicCode.syndromeIdeal,
    Published.CubicCode.syndromePolynomial, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_empty, Set.union_empty]
  rfl

end Published.Links.CubicCode

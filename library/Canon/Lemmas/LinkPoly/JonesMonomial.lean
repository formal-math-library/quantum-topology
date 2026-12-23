/-
A knot whose Jones polynomial is a monomial has Jones polynomial one.
-/
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.LinkPoly.JonesAtOne

/-!
# Monomial Jones polynomials

The Jones polynomial of a knot has the value `1` and the derivative `0` at `t = 1`.  A monomial with
this value and this derivative is `1`.  The units among the Laurent polynomials are monomials.

## Main results

* `LinkPoly.jones_eq_one_of_eq_C_mul_T`: a monomial Jones polynomial of a diagram with one component
  is `1`.
* `LinkPoly.jones_eq_one_of_isUnit`: so is one that is a unit.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {D : PD} {o : D.Orientation}

/-- In a diagram with one component both strands of a crossing belong to this component. -/
theorem circleSetoid_of_numComponents_eq_one (h : D.numComponentsB = 1) (a b : D.Dart) :
    StateCircles.circleSetoid D.edge D.opp a b := by
  have hc : StateCircles.numCircles D.edge D.opp ≤ 1 := by
    have := D.numComponents_eq
    omega
  exact Quotient.exact ((Finite.card_le_one_iff_subsingleton.1 hc).elim _ _)

/-- **A monomial Jones polynomial of a knot is `1`**: its coefficient is the value at `t = 1` and
its exponent the derivative there. -/
theorem jones_eq_one_of_eq_C_mul_T (h : D.numComponentsB = 1) {a k : ℤ}
    (hV : jones D o = C a * T k) : jones D o = 1 := by
  have h1 := jonesAt_one (R := ℤ) D o (by omega)
  rw [← eval₂_jones (RingHom.id ℤ), hV, h] at h1
  have ha : a = 1 := by simpa using h1
  have h2 := two_mul_sum_coeff_jones D o (by omega)
  rw [Finset.sum_congr rfl fun v _ => if_pos (circleSetoid_of_numComponents_eq_one h _ _),
    Finset.sum_const_zero, mul_zero, hV, ha, map_one, one_mul, T, AddMonoidAlgebra.coeff_single,
    Finsupp.support_single _ one_ne_zero] at h2
  have hk : k = 0 := by simpa using h2
  rw [hV, ha, hk, T_zero, map_one, one_mul]

/-- **A Jones polynomial of a knot that is a unit is `1`.** -/
theorem jones_eq_one_of_isUnit (h : D.numComponentsB = 1) (hV : IsUnit (jones D o)) :
    jones D o = 1 := by
  obtain ⟨k, a, -, hV⟩ := isUnit_iff_exists_C_mul_T.1 hV
  exact jones_eq_one_of_eq_C_mul_T h hV

end LinkPoly

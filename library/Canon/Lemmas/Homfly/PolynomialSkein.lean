/-
The skein relation of the HOMFLY polynomial.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialValues

/-!
# The skein relation of the HOMFLY polynomial

The HOMFLY polynomial `Homfly.polynomial` satisfies `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)`.

## Main results

* `Homfly.polynomial_skein_ball`, `Homfly.polynomial_skein_diagram`: the skein relation on the
  skein triples in a ball and on the triples of links through diagrams.
-/

open scoped Manifold

namespace Homfly

open Knot LaurentPolynomial

/-- Equivalent oriented links have the same HOMFLY polynomial. -/
theorem polynomial_eq_of_equivalent {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : K.Equivalent K') : polynomial K = polynomial K' :=
  polynomial_isHomflyPolynomial.1 n K K' h

/-- The skein relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` for a skein triple in a ball of the
3-sphere. -/
theorem polynomial_skein_ball {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    C (T (-1)) * polynomial Kp - C (T 1) * polynomial Km = T 1 * polynomial K0 := by
  have h1 := polynomial_isHomflyPolynomial.2.2.1 n m Kp Km K0 h
  rw [inv_inv] at h1
  exact h1

/-- The skein relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` for three links that have diagrams forming
a skein triple of diagrams. -/
theorem polynomial_skein_diagram {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Diagram.IsLinkSkeinTriple Kp Km K0) :
    C (T (-1)) * polynomial Kp - C (T 1) * polynomial Km = T 1 * polynomial K0 := by
  have h1 := polynomial_isHomflyPolynomial.linkSkein h
  rw [inv_inv] at h1
  exact h1

end Homfly

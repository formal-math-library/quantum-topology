/-
The symmetrised Alexander polynomial of a knot diagram and the knot complement.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.ComplementaryLemmas.AlexanderDiagram

/-!
# The symmetrised Alexander polynomial of a knot diagram

The symmetrised Alexander polynomial of a diagram of a knot `K` of the 3-sphere, in the variable
`T = t ^ (1 / 2)`, is the normalised Alexander polynomial of the complement of `K` at `t = T ^ 2`.
Both are read off a braid of which the knot is a closure.

## Main results

* `Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement`: a knot of the 3-sphere
  has exactly one normalised Alexander polynomial.
* `LinkPoly.symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere`: the diagram computes it.
-/

open scoped Manifold
open LaurentPolynomial

namespace Alexander

/-- A knot of the 3-sphere has exactly one normalised Alexander polynomial. -/
theorem existsUnique_isNormalizedAlexanderPolynomial_complement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ :=
  existsUnique_isAlexanderPolynomial_and_isConwayNormalized K

end Alexander

namespace LinkPoly

open Diagram

/-- **The diagram of a knot computes the normalised Alexander polynomial of the knot.** -/
theorem symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    symmetrizedAlexander P o = AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) Δ :=
  ComplementaryLemmas.AlexanderDiagram.symmetrizedAlexander_eq_mapDomain hP hΔ.1 hΔ.2

end LinkPoly

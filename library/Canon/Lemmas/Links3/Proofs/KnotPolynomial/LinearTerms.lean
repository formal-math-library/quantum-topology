import Canon.Bridge.Proofs.KnotPolynomial.QDegree
import Canon.Bridge.Proofs.Slope.DiagramColoredJones
import Canon.Lemmas.Slope.QuasiPolynomialTail
import Canon.Other.Proofs.KnotPolynomial.JonesSlopes
import Canon.Slope.JonesLinearTerm

/-!
# Quadratic quasi-polynomials and linear Jones terms

The predicate `Canon.IsEventuallyQuadraticQuasiPolynomial δ a b c` says that the sequence `δ` is
eventually the quadratic quasi-polynomial with the coefficients `a`, `b`, `c`, which the official
notion joins in one structure.

`Canon.degreeLinearTerms δ` is a set of rational numbers: the values of `2 b(n)` when the sequence
`δ` is eventually the quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`.  The set
`Slope.jonesLinearTerms D o` of a diagram of a knot consists of the real cluster points of `2 b(n)`
for the highest degrees of the coloured Jones polynomials of the diagram.

## Main results

* `Published3.Links.isEventuallyQuadraticQuasiPolynomial_iff`: eventual values of a quadratic
  quasi-polynomial, in both versions.
* `Published3.Links.jonesLinearTerms_eq_image`: the linear Jones terms of a diagram are the linear
  terms of its highest degrees.
* `Published3.Links.jonesLinearTerms_eq_image_diagramMaxDegree`: the same with the degrees of any
  diagram in period one of a knot of space isotopic to the knot.
-/

open Filter
open scoped Manifold

namespace Published3.Links

/-- A sequence is eventually the quadratic quasi-polynomial with the coefficients `a`, `b`, `c`
exactly when it eventually has the values of an official quadratic quasi-polynomial with these
coefficients. -/
theorem isEventuallyQuadraticQuasiPolynomial_iff {δ a b c : ℕ → ℚ} :
    Canon.IsEventuallyQuadraticQuasiPolynomial δ a b c ↔
      ∃ P : QuadraticQuasiPolynomial, (P.a = a ∧ P.b = b ∧ P.c = c) ∧
        ∀ᶠ n : ℕ in atTop, δ n = P.eval n := by
  constructor
  · exact fun h => ⟨⟨a, b, c, h.periodic⟩, ⟨rfl, rfl, rfl⟩, h.eventually_eq⟩
  · rintro ⟨P, ⟨rfl, rfl, rfl⟩, hP⟩
    exact ⟨P.exists_period, hP⟩

/-- The linear terms of a sequence of rational numbers are the cluster points of the doubled linear
coefficients of the quadratic quasi-polynomials that give it eventually. -/
theorem image_degreeLinearTerms (δ : ℕ → ℚ) :
    ((↑) : ℚ → ℝ) '' Canon.degreeLinearTerms δ =
      {x : ℝ | ∃ P : QuadraticQuasiPolynomial, (∀ᶠ n : ℕ in atTop, δ n = P.eval n) ∧
        MapClusterPt x atTop fun n : ℕ => ((2 * P.b n : ℚ) : ℝ)} := by
  ext x
  constructor
  · rintro ⟨-, ⟨a, b, c, h, n, rfl⟩, rfl⟩
    exact (QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_range
      (P := ⟨a, b, c, h.periodic⟩) h.eventually_eq).ge ⟨n, rfl⟩
  · rintro ⟨P, hP, hx⟩
    obtain ⟨n, hn⟩ := (QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_range hP).le ⟨P, hP, hx⟩
    exact ⟨2 * P.b n, ⟨P.a, P.b, P.c, ⟨P.exists_period, hP⟩, n, rfl⟩, hn⟩

/-- The linear Jones terms of a diagram of a knot are the linear terms of the highest powers of `q`
in its coloured Jones polynomials. -/
theorem jonesLinearTerms_eq_image (D : Diagram.PD) (o : D.Orientation) :
    Slope.jonesLinearTerms D o = ((↑) : ℚ → ℝ) '' Canon.degreeLinearTerms fun n =>
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) :=
  (image_degreeLinearTerms _).symm

/-- The linear Jones terms of a diagram of a knot of the 3-sphere are the linear terms of the
highest degrees of every diagram of a knot of space isotopic to it. -/
theorem jonesLinearTerms_eq_image_diagramMaxDegree {D : Diagram.PD} {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {E : Canon.LinkDiagram}
    (hD : D.IsDiagramOfSphere o K) (hL : K.IsotopicB L.toSphere)
    (hE : E.Represents L.toPeriodOne) :
    Slope.jonesLinearTerms D o =
      ((↑) : ℚ → ℝ) '' Canon.degreeLinearTerms (Canon.diagramMaxDegree E) := by
  rw [jonesLinearTerms_eq_image]
  refine congrArg (fun δ => ((↑) : ℚ → ℝ) '' Canon.degreeLinearTerms δ) (funext fun n => ?_)
  rw [hD.coloredJones_eq hL hE, LinkPoly.maxQDegree_toRatFunc_eq, Canon.diagramMaxDegree]

end Published3.Links

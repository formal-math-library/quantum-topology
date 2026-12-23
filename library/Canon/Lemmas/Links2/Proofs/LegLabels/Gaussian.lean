import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesWick

/-!
# The exponential of a quadratic below a given degree

The proofs write the Gaussian factor of a formal integral by the powers of the struts of a symmetric
weight, `FiniteTypeFoundations.DiagramSpace.expQuad`.  Its terms are those of the exponential series
`FiniteTypeFoundations.JacobiSeries.expStruts` of half the matrix of this weight.

## Main statements

* `Published2.Links.LegLabels.expQuad_eq_sum_component`: the exponential below a given degree.
* `Published2.Links.LegLabels.component_expStruts_eq`: the terms of the series.
-/

open FiniteTypeFoundations

namespace Published2.Links.LegLabels

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S : Type} [Fintype S]

/-- **The formal Gaussians agree.**  For every symmetric weight `w` of the pairs of colours and
every `m`, the exponential of half the struts of `w` below degree `m` is the sum of the terms below
degree `m` of the series `exp (Q / 2)`, where `Q` is the quadratic with the coefficients
`w {x, y}`. -/
theorem expQuad_eq_sum_component (w : Sym2 S → k) (m : ℕ) :
    DiagramSpace.expQuad w m = ∑ d ∈ Finset.range m, GradedCompletion.component _ d
      (JacobiSeries.expStruts k ((2⁻¹ : ℚ) • Matrix.of fun x y => w s(x, y))) := by
  have h : JacobiSeries.halfWeight w = (2⁻¹ : ℚ) • Matrix.of fun x y => w s(x, y) := by
    ext x y
    simp [JacobiSeries.halfWeight, Algebra.smul_def]
  rw [← JacobiSeries.truncation_expStruts_halfWeight, h]
  rfl

/-- **The series from the proofs' exponentials**: its term of degree `m` is the difference of two
successive exponentials below a degree. -/
theorem component_expStruts_eq (w : Sym2 S → k) (m : ℕ) :
    GradedCompletion.component _ m
        (JacobiSeries.expStruts k ((2⁻¹ : ℚ) • Matrix.of fun x y => w s(x, y))) =
      DiagramSpace.expQuad w (m + 1) - DiagramSpace.expQuad w m := by
  rw [expQuad_eq_sum_component, expQuad_eq_sum_component, Finset.sum_range_succ,
    add_sub_cancel_left]

end Published2.Links.LegLabels

/-
The one-dimensional integrand of the figure-eight knot with integer parameters.
-/
import Canon.StateIntegral.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The one-dimensional integrand of the figure-eight knot

Integrated over one of its two variables, the integrand of the state integral of the figure-eight
knot with the parameters `l`, `m` becomes `exp (2 π (ω₁ - ω₂) x) Φ_b(x) / Φ_b(-x - i ω₂)`, where
`ωⱼ = lⱼ b - mⱼ / b`.
-/

noncomputable section

open Complex

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

/-- The frequency `l b - m / b` of the parameters `l`, `m` of a tetrahedron. -/
def frequency (b : ℂ) (l m : ℤ) : ℂ :=
  l * b - m / b

/-- The one-dimensional integrand. -/
def lineIntegrand (b : ℂ) (l m : Bool → ℤ) (x : ℂ) : ℂ :=
  exp (2 * π * (frequency b (l false) (m false) - frequency b (l true) (m true)) * x) *
    (faddeevPhiC b x / faddeevPhiC b (-x - I * frequency b (l true) (m true)))

end FurtherTheorems.StateIntegral.FigureEight

end

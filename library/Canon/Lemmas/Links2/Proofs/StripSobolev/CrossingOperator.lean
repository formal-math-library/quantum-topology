import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularSections
import Canon.FloerAnalysis.CauchyRiemann

/-!
# The operator of a constant crossing

The stabilisation of Heegaard diagrams adds one coordinate to the equation of a holomorphic strip,
and in it the operator `∂/∂s + i ∂/∂t + i κ` with a constant `κ`.  This is the official
Cauchy-Riemann operator with multiplication by `i κ` as the term of order zero.
-/

open MeasureTheory Set FloerAnalysis
open scoped ENNReal

namespace Published2.Links.StripSobolev

/-- On the sections over the strip with values in `ℂ` and real boundary values, the only official
Cauchy-Riemann operator with multiplication by `i κ` as the term of order zero is the operator of a
constant crossing, for every real `κ` and every exponent. -/
theorem isCauchyRiemannOperator_iff_eq_crossingOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (κ : ℝ)
    (D : TR.StripSections 1 p →L[ℝ]
      Lp (Fin 1 → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
    IsCauchyRiemannOperator
        (fun _ => ((κ * Complex.I) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) D ↔
      D = Stab.crossingOperator κ :=
  ⟨fun h => CR.isCauchyRiemannOperator_unique h (Stab.crossingOperator_ae κ),
    fun h => h ▸ Stab.crossingOperator_ae κ⟩

end Published2.Links.StripSobolev

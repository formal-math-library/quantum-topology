/-
The translation-invariant Cauchy-Riemann operator of the Floer proofs is the official one.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedModelIndex
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.StripOperator

/-!
# The Cauchy-Riemann operator with a constant term

The proofs compare punctured polygons with an operator of the strip that is invariant under
translations, `FloerAnalysis.Punctured.stripModel`.  It is the official Cauchy-Riemann operator with
the constant term `i κ` and real boundary values.

## Main statement

* `Published2.Links.StripOperator.isCauchyRiemannOperator_iff_eq_stripModel`.
-/

open MeasureTheory Set FloerAnalysis FloerAnalysis.CR FloerAnalysis.Punctured
open scoped ENNReal

namespace Published2.Links.StripOperator

variable {d : ℕ} {κ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The operator with a constant term.**  For every real number `κ` a bounded operator on the maps
of class `W^{1,p}` of the strip with real boundary values is the official Cauchy-Riemann operator
with the term `i κ` of order zero exactly when it is `FloerAnalysis.Punctured.stripModel d κ p`. -/
theorem isCauchyRiemannOperator_iff_eq_stripModel
    {D : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))} :
    IsCauchyRiemannOperator (fun _ => (Complex.I * κ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) D ↔
      D = stripModel d κ p := by
  have h : (fun _ : ℝ × ℝ => (Complex.I * κ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) =
      diagTerm fun _ _ => κ := by
    funext x
    ext v k
    simp [diagTerm, mul_comm]
  rw [h]
  exact isCauchyRiemannOperator_iff_eq_crOperator (h ▸ memLp_top_const _)

end Published2.Links.StripOperator

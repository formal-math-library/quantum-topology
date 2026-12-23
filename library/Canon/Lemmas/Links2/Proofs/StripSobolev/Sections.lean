import Canon.Lemmas.FloerAnalysis.TR.StripEquation

/-!
# Sections over the strip with real boundary values

The sections of the proofs about the equation of a strip are the official space of maps of class
`W^{1,p}` on the strip with boundary conditions, in the case where the values lie in `ℂ^d` and the
boundary condition at every point of both edges is `ℝ^d`.

## Main results

* `realSubspace_eq_range`: the boundary condition is `ℝ^d` in `ℂ^d`.
* `stripSections_eq`: the sections are the official space for this condition.
-/

open MeasureTheory FloerAnalysis FloerAnalysis.TR
open scoped ENNReal

namespace Published2.Links.StripSobolev

/-- The vectors with real entries form the image of `ℝ^d` in `ℂ^d`. -/
theorem realSubspace_eq_range (d : ℕ) :
    CR.realSubspace d = LinearMap.range (Complex.ofRealCLM.toLinearMap.compLeft (Fin d)) := by
  ext v
  refine ⟨fun h => ⟨fun k => (v k).re, funext fun k => Complex.ext rfl (h k).symm⟩, ?_⟩
  rintro ⟨w, rfl⟩ k
  exact Complex.ofReal_im (w k)

/-- The sections of the proofs are the official space of maps of class `W^{1,p}` on the strip with
values in `ℂ^d` for the constant boundary condition `ℝ^d` on both edges. -/
theorem stripSections_eq (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripSections d p =
      stripBoundarySpace
        (fun _ => LinearMap.range (Complex.ofRealCLM.toLinearMap.compLeft (Fin d)))
        (fun _ => LinearMap.range (Complex.ofRealCLM.toLinearMap.compLeft (Fin d))) p := by
  rw [← realSubspace_eq_range]

end Published2.Links.StripSobolev

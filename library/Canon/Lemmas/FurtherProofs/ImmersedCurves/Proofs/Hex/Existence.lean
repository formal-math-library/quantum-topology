/-
Admissible bordered diagrams of parametrised manifolds with torus boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.Existence

/-!
# Diagrams of bordered structures

Every bordered structure on an orientable manifold has an admissible diagram with a complex
structure, for the parametrisation read on the surface of the torus circle.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.Proofs.Existence`, over fewer
files.

## Main results

* `FloerTheory.BorderedUniqueness.exists_analytic`: the diagram.
-/

open scoped Manifold ContDiff
open BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FurtherProofs.ImmersedCurves FloerTheory.BorderedUniqueness

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M}

/-- **A bordered structure has an admissible diagram.** -/
theorem exists_analytic (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) M) (H : AnalyticBorderedDiagram torusCircle),
      H.Represents o (torusParametrisation φ) ∧ H.IsAdmissible := by
  obtain ⟨o, ho'⟩ := exists_isBorderedManifold ho hφ
  obtain ⟨H, hH⟩ := ho'.exists_isAdmissible_represents
  exact ⟨o, H, hH⟩

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves

/-
Every diagram of a link is diffeomorphic to itself.
-/
import Canon.Published2.LinkFloer.Moves

/-!
# The identity as a diffeomorphism of diagrams

## Main statement

* `Published2.LinkFloer.LinkDiagram.areDiffeomorphic_self`: a diagram is diffeomorphic to itself.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.LinkFloer.LinkDiagram

/-- The identity of the surface preserves the diagram. -/
theorem isPointedDiffeomorphism_identity (D : LinkDiagram) :
    PointedDiagram.IsPointedDiffeomorphism D.toPointedDiagram D.toPointedDiagram
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) := by
  refine ⟨fun x _ => ?_, rfl, rfl, image_id _⟩
  change 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : D.Surface → D.Surface) x : ℂ →L[ℝ] ℂ).det
  rw [mfderiv_id]
  simp [ContinuousLinearMap.det]

/-- The identity is a diffeomorphism of a diagram with numbered basepoints. -/
theorem areDiffeomorphic_self (D : LinkDiagram) : AreDiffeomorphic D D :=
  ⟨_, isPointedDiffeomorphism_identity D, rfl, fun _ => ⟨rfl, rfl⟩⟩

end Published2.LinkFloer.LinkDiagram

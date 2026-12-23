/-
Frames of links in a horizontal plane.
-/
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Links3.Knot.FrameExamples

/-!
# Frames of links in a horizontal plane

A link in the plane `x₂ = 0` is projected injectively, so its diagram has no crossings.

## Main definitions

* `Knot.flatFrame`: the frame of a link in the plane `x₂ = 0`.
-/

open Diagram

open scoped Manifold

namespace Knot

/-- The frame of a link in the plane `x₂ = 0`. -/
noncomputable def flatFrame {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i θ, L i θ 2 = 0) : Frame (loopsCode n) :=
  loopsFrame L (PlaneDiagram.ofLinkInjective L (vertProj_deriv_ne_zero_of_flat L h)
    (sameParam_of_vertProj_eq_of_flat L h)) (PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _)
    (PlaneDiagram.crossings_ofLinkInjective _ _ _)

end Knot

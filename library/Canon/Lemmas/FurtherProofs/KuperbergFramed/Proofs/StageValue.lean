/-
The scalars of a Heegaard diagram whose circles are sets of points.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStages
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar

/-!
# Scalars of stages

The moves that join two Heegaard diagrams of one manifold are moves of stages: the circles of a
stage have neither base points nor directions, and the surface has one marked point. A stage has the
scalar `z` for a framing when its circles can be based, directed and numbered in such a way that
they loosely present a homotopic framing, with the singular point of the combing at the marked
point, and give the scalar `z`.

## Main definitions

* `IsStageValue P F A z`: the stage `A` has the scalar `z` for the framing `F`.
-/

open CategoryTheory MonoidalCategory Set Kuperberg FloerAnalysis.MOV
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {X : Canon.ClosedOrientedManifold 3}

/-- The circles of the stage `A`, with some base points, directions and numbers, loosely present a
framing homotopic to `F`, with the singular point at the marked point of `A`, and give it the scalar
`z`. -/
def IsStageValue (P : TypedIntegrals H L)
    (F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (A : Stage X)
    (z : End (𝟙_ C)) : Prop :=
  ∃ (F' : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : X.carrier → ℝ)
    (α β : Fin A.diagram.d → Circle → X.carrier) (χ : EuclideanSpace ℝ (Fin 3) → X.carrier),
    Manifold.FramingHomotopic (.ofOther X.orientation) F F' ∧
      closure A.side = {p | h p ≤ 0} ∧ A.sideᶜ = {p | 0 ≤ h p} ∧
      (range fun i => range (α i)) = (range fun i => range (A.map ∘ A.diagram.lower i)) ∧
      (range fun j => range (β j)) = (range fun j => range (A.map ∘ A.diagram.upper j)) ∧
      A.IsAtPoint (χ 0) ∧ IsLooseElement P (.ofOther X.orientation) F' h α β χ z

end FurtherProofs.KuperbergFramed

/-
A stage with a scalar splits the manifold into two handlebodies.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Stages.CommonStageOfSides

/-!
# Stages with a scalar

The circles of a stage which has a scalar for some framing form a Heegaard diagram of the manifold.
So its surface splits the manifold into two handlebodies.

## Main results

* `IsStageValue.isSide`: the stage is at a side.
-/

open CategoryTheory MonoidalCategory FloerAnalysis.MOV
open scoped Manifold

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Stage X}
  {z : End (𝟙_ C)}

/-- **A stage with a scalar for a framing is at a side.** -/
theorem IsStageValue.isSide [ConnectedSpace X.carrier] (h : IsStageValue P F A z) :
    IsSide A.side := by
  obtain ⟨F', h, α, β, χ, -, hl, hu, -, -, -, -, θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := h
  have hs := hc.isHeegaardDiagram.isHeegaardSplitting
  rw [← hl, ← hu] at hs
  exact isSide_of_isHeegaardSplitting hs

end FurtherProofs.KuperbergFramed

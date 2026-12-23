/-
Stabilisations which change a diagram inside a given set only.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation

/-!
# Stabilisations placed in a set

A placed stabilisation changes the diagram inside the closed ball of a chart. It is placed in a set of
the manifold when there is such a ball in the set.

## Main definitions

* `FurtherProofs.FloerNaturality.IsPlacementBall`: the balls of a placed stabilisation.
* `FurtherProofs.FloerNaturality.IsPlacedIn`: the stabilisations placed in a set.
-/

open Metric Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}

/-- The closed unit ball of the chart `c` meets the old surface in the disc at which the sum is formed,
it contains the rest of the new surface, and outside it the handlebodies are the same. -/
structure IsPlacementBall (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4))
    (h : K.ConnectedSum ε → D'.Surface) (c : OpenPartialHomeomorph X.carrier E3) : Prop where
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier
  closedBall_subset : closedBall 0 1 ⊆ c.target
  inter_eq : c.symm '' closedBall 0 1 ∩ range D.inclusion =
    D.inclusion '' (K.chart.symm '' closedBall 0 1)
  mem_ball : ∀ q ∉ K.oldPart ε '' (K.chart.symm '' closedBall 0 1)ᶜ,
    D'.inclusion (h q) ∈ c.symm '' closedBall 0 1
  lowerBody_eq : D'.lowerBody \ (c.symm '' closedBall 0 1) = D.lowerBody \ (c.symm '' closedBall 0 1)
  upperBody_eq : D'.upperBody \ (c.symm '' closedBall 0 1) = D.upperBody \ (c.symm '' closedBall 0 1)

/-- The diagram `D'` with the path `J'` is the stretched stabilisation of `D` by the datum `K`, placed
in the set `B`. -/
def IsPlacedIn (B : Set X.carrier) (K : StabilisationDatum D J) (ε : ℝ)
    (D' : AnalyticDiagram X.orientation)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x) : Prop :=
  D'.genus = D.genus + 1 ∧
    ∃ (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ D'.Surface),
      K.IsPlacedBy ⟨ε, hε⟩ D' J' h ∧
        ∃ c, IsPlacementBall (D' := D') K ⟨ε, hε⟩ h c ∧ c.symm '' closedBall 0 1 ⊆ B

end FurtherProofs.FloerNaturality

end

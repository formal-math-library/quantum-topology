/-
Framed Heegaard diagrams which present a framing in a given chart.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Kuperberg.Presentation

/-!
# Framed diagrams in a chart

A scalar of a framed 3-manifold comes from a framed Heegaard diagram which presents the framing. The
definition here keeps the chart around the singular point of the combing, and forgets the numbers of
the diagram.

## Main definitions

* `IsFramedIn o F H₁ H₂ α β χ`: the diagram `(α, β)`, framed by `F`, presents `F` in the chart `χ`.
-/

open Kuperberg
open IsPresentedFraming (IsPresentedIn)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- The Heegaard diagram `(α, β)`, framed by `F`, is a framed diagram, and it presents the framing
`F` in the chart `χ` around the singular point of the combing. -/
def IsFramedIn (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  IsPresentedIn o F H₁ H₂ α β χ ∧
    ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
      IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t

end FurtherProofs.KuperbergFramed

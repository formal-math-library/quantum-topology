/-
The facts about triangles of a quadruple that split the diagonal of a square.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain

/-!
# The inputs about triangles of a quadruple

The two facts about the triangles of a quadruple that the splitting along a translate takes as
inputs.

## Main definitions

* `FloerAnalysis.Link.IsMaslovRule`: a function changes by `μ - 2 ∑ n_w` along every class.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Link

open _root_.FloerAnalysis

/-- Along every class the function changes by the index less twice the sum of the multiplicities
at the basepoints. -/
def IsMaslovRule (D : PointedDiagram) (M : D.Generator → ℤ) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw

end FurtherProofs.RationalSurgery.FloerAnalysis.Link

end

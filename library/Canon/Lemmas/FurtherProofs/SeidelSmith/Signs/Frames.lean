/-
Complex frames that carry real vectors onto the tangent spaces of a subset.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic

/-!
# Frames along a subset

A totally real submanifold of a complex manifold is framed if complex linear frames along it carry
`ℝ^d` onto its tangent spaces.  A submanifold of a vector space is stably framed if its tangent
spaces have a frame after two real directions are added.

## Main definitions

* `SeidelSmith.IsTangentFrame`: frames of the ambient manifold adapted to a subset.
* `SeidelSmith.IsStablyFramed`: frames after two directions are added.
-/

open Set HeegaardFloer EmbeddedKahler FloerAnalysis.Orientation Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The complex linear frames `a` carry `ℝ^d` onto the tangent spaces of `T`, smoothly. -/
structure IsTangentFrame {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (T : Set X) (a : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :
    Prop where
  bijective : ∀ x ∈ T, Bijective (a x)
  image : ∀ x ∈ T, a x '' realVectors d = tangentVectors T x
  extendsLocally : ExtendsLocallyAlong T a

/-- The tangent spaces of the subset `L` have a smooth frame after two real directions are added. -/
def IsStablyFramed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : ℕ) (L : Set E) :
    Prop :=
  ∃ f : E → (Fin (d + 2) → ℝ) →L[ℝ] E × (Fin 2 → ℝ), ContDiff ℝ ∞ f ∧
    ∀ y ∈ L, BijOn (f y) univ {v | v.1 ∈ tangent L y}

end SeidelSmith

/-
Diagrams on the surface of a given one.
-/
import Canon.FloerAnalysis.Moves
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram

/-!
# Diagrams on one Heegaard surface

Two diagrams of a manifold may share the handlebodies, so the surface, and the lower circles, and
differ in the upper circles, the basepoint and the complex structure.

## Main definition

* `FloerTheory.TwistedInfinity.IsOverlay D b z E e`: the diffeomorphism `e` over the manifold shows
  that `E` is such a diagram, with the upper circles `b` and the basepoint `z`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- The diffeomorphism `e` over the manifold shows that the diagram `E` has the handlebodies and
the lower circles of `D`, the upper circles `b` and the basepoint `z`. -/
structure IsOverlay (D : AnalyticDiagram o) (b : Fin (D.genus + 1 - 1) → Circle → D.Surface)
    (z : D.Surface) (E : AnalyticDiagram o)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) : Prop where
  /-- The genus is the same. -/
  genus_eq : E.genus = D.genus
  /-- So is the lower handlebody. -/
  lowerBody_eq : E.lowerBody = D.lowerBody
  /-- So is the upper handlebody. -/
  upperBody_eq : E.upperBody = D.upperBody
  /-- The diffeomorphism lies over the manifold. -/
  inclusion_apply : ∀ x, E.inclusion (e x) = D.inclusion x
  /-- It preserves the orientation. -/
  isOrientationPreservingOn : IsOrientationPreservingOn e univ
  /-- It carries the lower circles to the lower circles. -/
  range_lower : range (fun i => range (e ∘ D.lower i)) = range (range ∘ E.lower)
  /-- It carries the given circles to the upper circles. -/
  range_upper : range (fun i => range (e ∘ b i)) = range (range ∘ E.upper)
  /-- It carries the given point to the basepoint. -/
  apply_basepoint : e z = E.basepoint

end FloerTheory.TwistedInfinity

end

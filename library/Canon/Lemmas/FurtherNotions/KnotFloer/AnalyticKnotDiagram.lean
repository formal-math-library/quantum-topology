/-
Diagrams of knots with analytic data as diagrams of knot-filtered complexes.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.IntegralHomology

/-!
# Diagrams of knots with analytic data

A Heegaard diagram of the three-sphere with analytic data, together with a second basepoint, that is
a diagram of a knot has the form asked for by the knot-filtered complex of the knot.

## Main results

* `FurtherNotions.KnotFloer.isDiagramOf_of_isKnotDiagram`.
-/

open HeegaardFloer Set

open scoped Manifold

namespace FurtherNotions.KnotFloer

/-- A diagram of a knot with analytic data is a diagram for the knot-filtered complex of the knot.
-/
theorem isDiagramOf_of_isKnotDiagram {D : AnalyticDiagram (Manifold.sphereOrientation 3)}
    {z : D.Surface} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper) D.basepoint z K := by
  have e : ∀ p : D.Surface, (fun _ : Fin 1 => D.inclusion p) = ![D.inclusion p] := fun p =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hi := D.isDiagram.complexStructure.isEmbedding.injective
  exact ⟨D.lowerBody, D.upperBody, fun i => D.inclusion ∘ D.lower i,
    fun i => D.inclusion ∘ D.upper i, D.inclusion, e _ ▸ e _ ▸ h, e _ ▸ D.isDiagram,
    fun _ => (range_comp _ _ ▸ preimage_image_eq _ hi).symm,
    fun _ => (range_comp _ _ ▸ preimage_image_eq _ hi).symm⟩

end FurtherNotions.KnotFloer

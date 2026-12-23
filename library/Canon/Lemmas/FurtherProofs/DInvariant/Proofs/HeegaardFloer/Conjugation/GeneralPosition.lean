import Canon.Lemmas.HeegaardFloer.Conjugation.Curves
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.Continuation

/-!
# General position and conjugation

The disks of index one of the conjugate diagram are the reflected disks of the diagram, and a
transverse crossing of the divisor of a point gives one of the divisor of the same point on the
conjugate surface.  So the point of a connected sum in general position for a class of vector
fields is in general position for the conjugate class in the conjugate datum.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.Conjugation.isConjugateCurves_conjugateDiagram`: the
  circles of the two diagrams. -/

open Set Metric

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer.Conjugation

open _root_.HeegaardFloer _root_.HeegaardFloer.Conjugation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The circles of the conjugate diagram are the images of those of the diagram, exchanged. -/
theorem isConjugateCurves_conjugateDiagram :
    IsConjugateCurves (conjugateHomeomorph D) (range ∘ D.lower) (range ∘ D.upper)
      (range ∘ (conjugateDiagram D).lower) (range ∘ (conjugateDiagram D).upper) := by
  obtain ⟨hac, hbc, had, hbd⟩ := IsConjugateDiagram.isClosed_and_disjoint D
  exact ⟨isAntiBiholomorphic_conjugateHomeomorph D,
    ⟨1, fun k => range_comp (toConj D.Surface) (D.upper k)⟩,
    ⟨1, fun k => range_comp (toConj D.Surface) (D.lower k)⟩, hac, hbc, had, hbd⟩

end FurtherProofs.DInvariant.HeegaardFloer.Conjugation

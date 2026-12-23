import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Published3.HeegaardFloer.SphereDiagram

/-!
# The Heegaard diagram of genus zero of the three-sphere

The proofs about Heegaard Floer homology use this diagram under another name.

## Main results

* `Published3.Links.analyticDiagram_eq_sphereDiagram`: the two diagrams are the same.
-/

namespace Published3.Links

/-- **The diagram of genus zero agrees**: the diagram of the proofs is the official one. -/
theorem analyticDiagram_eq_sphereDiagram :
    HeegaardFloer.SphereDiagram.analyticDiagram = Published3.sphereDiagram := by
  unfold HeegaardFloer.SphereDiagram.analyticDiagram sphereDiagram
  congr 1
  · exact HeegaardFloer.SphereDiagram.lower_eq
  · exact HeegaardFloer.SphereDiagram.upper_eq
  · exact (HeegaardFloer.SphereDiagram.eq_embed (fun _ => rfl) rfl).symm
  · unfold HeegaardFloer.SphereMetric.roundMetric SphereDiagram.roundMetric
    congr 1
    exact funext fun p => (SphereDiagram.fubiniStudyMetric_chartAt p).symm

end Published3.Links

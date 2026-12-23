/-
The canonical conjugate of a vertex.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram

/-!
# The conjugate vertex

A vertex of the system has a conjugate on the conjugate diagram, with the conjugate path, as soon
as that diagram is admissible for the conjugate class and that path is generic.

## Main definitions

* `FloerAnalysis.FloerVertex.conjugate`: the conjugate vertex.

## Main results

* `FloerAnalysis.FloerVertex.isConjugate_conjugate`: it is a conjugate.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.FloerVertex

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The vertex on the conjugate diagram with the conjugate path. -/
def conjugate (n : FloerVertex X f s)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s')
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram)) :
    FloerVertex X f s' where
  diagram := conjugateDiagram n.diagram
  path := conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path
  inclusion_basepoint := n.inclusion_basepoint
  isAdmissible := hadm
  mem_generic := hP

/-- **The conjugate vertex is a conjugate** of the vertex. -/
theorem isConjugate_conjugate (n : FloerVertex X f s)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s')
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram)) :
    n.IsConjugate (n.conjugate hadm hP) (conjugateHomeomorph n.diagram) :=
  ⟨isConjugateDiagram_conjugateDiagram n.diagram, intertwinesPaths_conjPath _ n.path⟩

end FloerAnalysis.FloerVertex

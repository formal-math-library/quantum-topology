/-
Resolving the vertices of a closed Jacobi diagram with named edges.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Resolution

/-!
# Resolving a closed Jacobi diagram with named edges

The proofs write a closed Jacobi diagram by names of its edges: a word of names along each component
of the skeleton, and a triple of names for each trivalent vertex. `ChordResolution.eval` resolves
the vertices one after the other by the STU relation. On a circle the result is the official
resolution `Published2.JacobiDiagram.resolveChords` of the class of the diagram.

## Main statement

* `Published2.Links.Jacobi.eval_words`: the resolution of a diagram with named edges.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

/-- **The resolution of a diagram with named edges** is the official resolution: for every closed
Jacobi diagram `D` on the circle whose components all meet the circle, and any names of its edges,
resolving the vertices in the sense of the proofs gives the part with `n` chords of the official
resolution of the class of `D`. -/
theorem eval_words (R : Type*) [CommRing R] {n : ℕ} {D : JacobiDiagram Skeleton.circle Empty}
    (h : D.HasNoClosedComponent) {lab : D.Ends → ℕ} (hl : D.IsEdgeLabelling lab) :
    ChordResolution.eval R n (ChordResolution.words D lab) (ChordResolution.triples D lab) =
      ChordDiagram.Space.toFramed 1 n R
        (JacobiDiagram.resolveChords R (closedSpaceEquiv R (JacobiModule.mk D h))) := by
  rw [← resolution_eq]
  exact (ChordResolution.resolveDiagram_eq hl).symm.trans
    (JacobiModule.lift_mk (fun D => ChordResolution.resolveDiagram R n D.1) _ D h).symm

end Published2.Links.Jacobi

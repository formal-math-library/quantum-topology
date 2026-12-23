import Canon.Published3.Virtual.WalkMatrix
import Canon.Lemmas.Links3.Proofs.Virtual.GaussDiagrams
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Basic

/-!
# The transition matrix of a link diagram

The proof of the Melvin–Morton expansion uses the matrix `Canon.MelvinMorton.normLeadingMatrix` of
the crossings of a link diagram.  It is the transition matrix `Published3.GaussDiagram.walkMatrix`
of the random walk on the same diagram.  Only the marks of the two strands of a crossing differ: the
first matrix marks the upper strand by `true`, the second by `false`.

## Main result

* `normLeadingMatrix_eq_submatrix`: the two matrices agree, once the marks are exchanged.
-/

namespace Published3.Links.WalkMatrix

open GaussDiagrams GaussDiagramB

variable {R : Type*} [CommRing R]

/-- **The transition matrix of a link diagram.**  The leading matrix of the crossings of a link
diagram is the transition matrix of the random walk on its Gauss diagram, with the marks of the
upper and of the lower strands exchanged. -/
theorem normLeadingMatrix_eq_submatrix (T : Rˣ) (D : Canon.LinkDiagram) :
    Canon.MelvinMorton.normLeadingMatrix T D =
      (GaussDiagram.walkMatrix (linkGaussEquiv.symm D.gaussDiagram) T).submatrix
        (endFlip D.numCrossings) (endFlip D.numCrossings) := by
  refine Matrix.ext fun ⟨a, b⟩ y => ?_
  show _ = GaussDiagram.walkMatrix ⟨D.numCrossings,
    (endFlip D.numCrossings).symm.permCongr D.nextVisit,
    fun c => if D.isPositive c then 1 else -1, D.numFreeCircles⟩ T (a, !b) (y.1, !y.2)
  have h : ∀ x, (endFlip D.numCrossings).symm (D.nextVisit x) = (y.1, !y.2) ↔ y = D.nextVisit x :=
    fun x => (endFlip D.numCrossings).symm_apply_eq.trans (by simp [eq_comm])
  cases b <;> cases hp : D.isPositive a <;>
    simp [GaussDiagram.walkMatrix, h, hp, mul_sub, neg_add_eq_sub, Pi.single_apply,
      Canon.MelvinMorton.normLeadingMatrix, Canon.MelvinMorton.crossingMatrix,
      Canon.MelvinMorton.lowerUnit, Canon.MelvinMorton.stepUnit]

end Published3.Links.WalkMatrix

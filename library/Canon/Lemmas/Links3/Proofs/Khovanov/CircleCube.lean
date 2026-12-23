import Canon.Lemmas.Khovanov.ArcAlgebra.CircleCube
import Canon.Lemmas.Khovanov.Incidence

/-!
# The cube of circles of a link diagram

`KhovanovB.CircleCube` is a cube of circles given abstractly, with generators and an incidence
matrix.  A planar link diagram has such a cube, whose generators are the enhanced states of the
diagram and whose matrix is that of the Khovanov differential.

## Main definitions and results

* `Published3.Links.CircleCube.diagramCube`: the cube of a planar diagram.
* `Published3.Links.CircleCube.genEquiv`: its generators are the enhanced states, with
  `genEquiv_fst` and `genEquiv_snd`.
* `Published3.Links.CircleCube.mat_genEquiv`: its matrix is that of the Khovanov differential.
-/

namespace Published3.Links.CircleCube

open KhovanovB KhovanovB.CubeCommutes

variable {D : Diagram.PD} (h : D.IsPlanar)

/-- The cube of circles of a planar diagram: the circles of the states, with marked points on the
two strands at every crossing. -/
def diagramCube : KhovanovB.CircleCube D.numCrossings where
  Pt := D.Edge
  Circle := D.Circle
  circ := D.circleOf
  p c := D.edgeOf (c, 0)
  q c := D.edgeOf (c, 2)
  surj := D.circleOf_surjective
  ms s c hs := mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs) s _ c hs rfl
  sq := by
    ext x z
    exact PlanarCube.incidence_comp_self h x z

/-- The generators of the cube of a planar diagram are its enhanced states. -/
def genEquiv : EnhancedState D ≃ (diagramCube h).Gen :=
  EnhancedState.equivSigma D

/-- The state of a generator is that of the enhanced state. -/
theorem genEquiv_fst (x : EnhancedState D) : (genEquiv h x).1 = x.state :=
  rfl

/-- The labels of a generator are those of the enhanced state. -/
theorem genEquiv_snd (x : EnhancedState D) : (genEquiv h x).2 = x.label :=
  rfl

/-- The entry of the matrix at `x`, `y` is the coefficient of `y` in the Khovanov differential of
`x`. -/
theorem mat_genEquiv (x y : EnhancedState D) :
    (diagramCube h).mat (genEquiv h x) (genEquiv h y) = differentialCoeff D y x :=
  (incidence_eq_planarCube h x y).symm

end Published3.Links.CircleCube

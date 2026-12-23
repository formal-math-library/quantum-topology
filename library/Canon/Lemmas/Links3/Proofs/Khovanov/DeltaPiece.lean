import Canon.Lemmas.Dowlin.DeltaPieces
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Published3.Khovanov.DeltaGrading

/-!
# The delta-grading on the reduced Khovanov complex, before and after the shifts

`KhovanovB.deltaPiece D p c` consists of the rational chains of the reduced Khovanov complex whose
generators have the value `c` of the degree minus twice the height, both taken before the shifts
that an orientation of the diagram gives.  It is the piece of the `δ`-grading
`Published3.Khovanov.reducedDeltaGrading` of the degree `c + n₊ - 1` for any orientation with `n₊`
positive crossings.

## Main results

* `Published3.Links.deltaPiece_eq_reducedDeltaGrading`: the two pieces are equal.
-/

open Diagram KhovanovB

namespace Published3.Links

/-- **The `δ`-grading before and after the shifts.**  The chains with the value `c` of the degree
minus twice the height, before the shifts, are those of the `δ`-degree `c + n₊ - 1`, where `n₊` is
the number of positive crossings of the oriented diagram. -/
theorem deltaPiece_eq_reducedDeltaGrading {D : PD} (o : D.Orientation) (p : D.Edge) (c : ℤ) :
    deltaPiece D p c = Khovanov.reducedDeltaGrading ℚ D o p
      (c + (Finset.univ.filter fun e : D.Crossing => D.sign o e = 1).card - 1) := by
  ext f
  rw [mem_deltaPiece, Khovanov.reducedDeltaGrading, mem_span_basisFun_iff]
  refine forall₂_congr fun x _ => ?_
  change _ ↔ x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o = _
  unfold EnhancedState.quantumDegree EnhancedState.homologicalDegree EnhancedState.pDegree
    EnhancedState.qDegree EnhancedState.height
  omega

end Published3.Links

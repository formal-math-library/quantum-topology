import Canon.Lemmas.Khovanov.RankTwoInvariance
import Canon.Lemmas.Links.Proofs.Khovanov.RankTwo

/-!
# The two degrees of an enhanced state

The proof that the complex of a rank two Frobenius algebra is invariant under the Reidemeister moves
attaches to every enhanced state of an oriented diagram its place in the complex and a degree. They
are the homological degree and the negative of the quantum degree.

## Main results

* `Published.Links.RankTwo.stateGrading_eq`: the value at an enhanced state.
* `Published.Links.RankTwo.stateGrading_eq_iff`: the comparison with the two gradings of the
  Khovanov complex.
-/

open Diagram KhovanovB Module

namespace Published.Links.RankTwo

/-- The value of `KhovanovB.RankTwo.stateGrading` at an enhanced state of an oriented diagram
consists of its homological degree `KhovanovB.EnhancedState.homologicalDegree` and the negative of
its quantum degree `KhovanovB.EnhancedState.quantumDegree`. -/
theorem stateGrading_eq {D : PD} (o : D.Orientation) (x : EnhancedState D) :
    RankTwo.stateGrading D o x = (x.homologicalDegree o, -x.quantumDegree o) := by
  rw [homologicalDegree_eq, quantumDegree_eq, neg_add, ← degreeShift_eq]
  rfl

/-- **The two degrees of an enhanced state.**  The generator of an enhanced state `x` of an oriented
diagram lies in the piece of degree `i` of `KhovanovB.homologicalGrading` and in the piece of degree
`j` of `KhovanovB.quantumGrading` exactly when the value of `KhovanovB.RankTwo.stateGrading` at `x`
is `(i, -j)`. -/
theorem stateGrading_eq_iff (R : Type*) [CommRing R] [Nontrivial R] {D : PD} (o : D.Orientation)
    (i j : ℤ) (x : EnhancedState D) :
    RankTwo.stateGrading D o x = (i, -j) ↔
      Pi.basisFun R (EnhancedState D) x ∈ homologicalGrading R D o i ⊓ quantumGrading R D o j := by
  rw [stateGrading_eq, Prod.mk.injEq, neg_inj, Submodule.mem_inf, homologicalGrading,
    quantumGrading, basisFun_mem_span_iff, basisFun_mem_span_iff, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq]

end Published.Links.RankTwo

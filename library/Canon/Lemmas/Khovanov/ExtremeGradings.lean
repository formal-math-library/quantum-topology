/-
The invariants `s_min` and `s_max` of Lee homology as the extreme gradings of its nonzero classes.
-/
import Canon.Khovanov.Rasmussen

/-!
# `s_min` and `s_max` as extreme gradings

`KhovanovB.sMin` and `KhovanovB.sMax` are defined with the grading of a class written out: a
class has the grading `i` when it lies in the term `i` of the induced filtration of Lee homology
and not in the term `i + 1`. That condition is `FilteredComplex.HasGrading`, and the two lemmas
here restate the definitions with it, so that the results on the gradings of a filtered module
apply to the set of gradings of the nonzero classes.

## Main results

* `KhovanovB.sMin_eq_sInf_gradings`: `s_min` is the infimum of the gradings of the nonzero
  classes.
* `KhovanovB.sMax_eq_sSup_gradings`: `s_max` is their supremum.
-/

namespace KhovanovB

open FilteredComplex

variable (D : Diagram.PD) (o : D.Orientation)

/-- The invariant `s_min` of an oriented diagram is the infimum of the gradings of the nonzero
classes of its Lee homology, a class having the grading `i` when it lies in the term `i` of the
filtration and not in the term `i + 1`. -/
theorem sMin_eq_sInf_gradings :
    sMin D o = sInf {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} :=
  rfl

/-- The invariant `s_max` of an oriented diagram is the supremum of the gradings of the nonzero
classes of its Lee homology. -/
theorem sMax_eq_sSup_gradings :
    sMax D o = sSup {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} :=
  rfl

end KhovanovB

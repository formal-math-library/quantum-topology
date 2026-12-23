import Canon.Lemmas.Lee.Corner
import Canon.Lemmas.Lee.DartCube
import Canon.Published.Khovanov.Shifts
import Canon.Published2.LeeHomology.Gradings

/-!
# The gradings of Lee homology in the proofs

The proofs on Lee homology shift the degrees of a link diagram by any integer, and have their own
name for the shift of an oriented diagram.

## Main statements

* `Published2.Links.Lee.degreeShift_eq_crossingShift`: the shift of an oriented diagram is the
  official degree shift.
* `Published2.Links.Lee.mem_leeGradings_iff`: the gradings of the nonzero classes are the official
  ones, up to the difference of the shifts.
* `Published2.Links.Lee.gradings_eq_leeGradings`: for the official shift they are the official ones.
-/

open Diagram KhovanovB

namespace Published2.Links.Lee

/-- **The degree shift**: the shift of the degrees of an oriented link diagram in the proofs is the
official one, the number of positive crossings minus twice the number of negative crossings. -/
theorem degreeShift_eq_crossingShift (D : PD) (o : D.Orientation) :
    Published.Khovanov.degreeShift D o = crossingShift D o := rfl

/-- **The gradings of Lee homology**: with any shift `e` of the degrees, the gradings of the nonzero
classes in the proofs are the official gradings, moved by the difference of `e` and the official
degree shift. -/
theorem mem_leeGradings_iff (D : PD) (o : D.Orientation) (e i : ℤ) :
    i ∈ leeGradings D e ↔
      i + (Published.Khovanov.degreeShift D o - e) ∈ LeeHomology.gradings D o := by
  rw [← gradings_eq_leeGradings_of_span D
    (fun n => qFiltration D o (n + (Published.Khovanov.degreeShift D o - e))) e fun n => ?_]
  · refine exists_congr fun x => and_congr_right fun _ => ?_
    simp only [FilteredComplex.HasGrading, leeFiltration, FilteredComplex.inducedFiltration,
      add_right_comm i 1]
  · simp only [qFiltration, degreeShift_eq_crossingShift, crossingShift]
    congr! 4
    constructor <;> intro h <;> linarith

/-- With the official degree shift, the gradings of the nonzero classes of Lee homology in the
proofs are the official gradings. -/
theorem gradings_eq_leeGradings (D : PD) (o : D.Orientation) :
    LeeHomology.gradings D o = leeGradings D (Published.Khovanov.degreeShift D o) := by
  ext i
  rw [mem_leeGradings_iff D o, sub_self, add_zero]

end Published2.Links.Lee

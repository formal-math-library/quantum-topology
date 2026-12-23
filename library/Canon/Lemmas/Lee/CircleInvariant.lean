/-
Rasmussen's invariant of a circle.
-/
import Canon.Khovanov.Rasmussen
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Lee.Corner

/-!
# Rasmussen's invariant of a circle

## Main results

* `KhovanovB.sMax_of_numCrossings_eq_zero`
* `KhovanovB.rasmussenS_of_numCrossings_eq_zero`
-/

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

/-- `s_max` of a planar diagram with one component and no crossing, a circle, is `1`. -/
theorem sMax_of_numCrossings_eq_zero (o : D.Orientation) (h : D.IsPlanar)
    (h0 : D.numCrossings = 0) (h1 : D.numComponentsB = 1) : sMax D o = 1 := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have hl : D.loops = 1 := by rw [← D.numComponents_of_numCrossings_eq_zero h0, h1]
  have hg : {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} =
      leeGradings D 0 := by
    refine gradings_eq_leeGradings_of_span D (qFiltration D o) 0 fun n => ?_
    unfold qFiltration
    simp
  change sSup {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i} = 1
  rw [hg, leeGradings_of_positive h h1 o (fun c => hE.elim c) 0,
    D.numCircles_eq_loops_of_crossingless h0, hl, csSup_pair]
  norm_num

/-- **Rasmussen's invariant of a circle.**  Rasmussen's invariant of a planar diagram with one
component and no crossing is `0`. -/
theorem rasmussenS_of_numCrossings_eq_zero (o : D.Orientation) (h : D.IsPlanar)
    (h0 : D.numCrossings = 0) (h1 : D.numComponentsB = 1) : rasmussenS D o = 0 := by
  unfold rasmussenS
  rw [sMax_of_numCrossings_eq_zero o h h0 h1, sub_self]

end KhovanovB

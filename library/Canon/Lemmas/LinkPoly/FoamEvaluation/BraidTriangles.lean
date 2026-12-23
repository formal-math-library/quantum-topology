/-
The arcs between the crossings of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode

/-!
# Arcs of a drawn braid closure

An arc leaves the crossing of a letter at one of its two positions and goes on to the next letter
at this position.

* `GlFoam.BraidDrawing.arcEnd_eq`: the end of the arc from a crossing.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The arc from a segment of a crossing goes to the next letter at the position where the segment
ends, and there it is the segment from this position. -/
theorem arcEnd_eq {c c' : Fin w.length} {l l' : Bool}
    (hpos : (bif l' then hi w c' else lo w c') = bif l then lo w c else hi w c)
    (hnext : Braid.IsCyclicNext (Braid.Touches w (bif l then lo w c else hi w c).1) c c') :
    (diagram w).arcEnd (c, l) = (c', l') := by
  obtain ⟨p, q, hs, hq, -, -, hqv⟩ := out_position w c l
  obtain ⟨p', q', hs', -, -, hpv', -⟩ := out_position w c' l'
  have e : q = bif l then lo w c else hi w c := by
    cases l <;> exact Fin.ext (by simpa [lo, hi] using hqv)
  have e' : p' = bif l' then hi w c' else lo w c' := by
    cases l' <;> exact Fin.ext (by simpa [lo, hi] using hpv')
  have h := arcTo_next w hq (e ▸ hnext)
  rw [show q = p' by rw [e, e', hpos]] at h
  rw [show seg w _ p = (diagram w).strand (c, l) from hs.symm,
    show seg w _ p' = (diagram w).strand (c', l') from hs'.symm, DrawnDiagram.arcTo_iff] at h
  exact ((diagram w).strand_injective h).symm

end BraidDrawing

end GlFoam

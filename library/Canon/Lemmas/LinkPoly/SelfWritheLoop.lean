/-
The self-writhe of a diagram with one more circle.
-/
import Canon.Lemmas.LinkPoly.KauffmanDescent

/-!
# The self-writhe of a diagram with one more circle

## Main results

* `LinkPoly.KauffmanDescent.selfWrithe_addLoop`: a circle without crossings does not change the
  self-writhe of a diagram.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram

variable {R : Type*} [CommRing R]

/-- Adding a circle without crossings does not change the signs of the self-crossings. -/
theorem selfWrithe_addLoop (D : PD) : selfWrithe D.addLoop = selfWrithe D := by
  obtain ⟨o⟩ := D.addLoop.nonempty_orientation
  have e1 := selfWrithe_eq D.addLoop o
  have e2 := selfWrithe_eq D ⟨o.out, o.out_edge, o.out_opp, fun _ => false⟩
  rw [e1, e2]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : D.addLoop.componentOf (c, 0) = D.addLoop.componentOf (c, 1) ↔
      D.componentOf (c, 0) = D.componentOf (c, 1) := componentOf_addLoop_eq_iff D _ _
  by_cases hc : D.addLoop.componentOf (c, 0) = D.addLoop.componentOf (c, 1)
  · rw [if_pos hc, if_pos (hiff.1 hc)]
    rfl
  · rw [if_neg hc, if_neg fun h => hc (hiff.2 h)]

end KauffmanDescent

end LinkPoly

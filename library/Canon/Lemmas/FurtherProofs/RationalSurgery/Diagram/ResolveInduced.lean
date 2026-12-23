/-
The orientation induced on the smoothing of a crossing that respects an orientation.
-/
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.Resolve

/-!
# The induced orientation of the oriented smoothing

The smoothing of a crossing of an oriented diagram that respects the directions of the strands
carries an orientation induced from the diagram: every arc of the smoothed diagram is made of
arcs of the diagram and of arcs of the smoothing, and all of them are traversed in one direction.
Hence every crossing of an oriented diagram belongs to a skein triple.

## Main results

* `Diagram.PD.exists_isInduced`: the oriented smoothing carries an induced orientation.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PD

variable (D : PD) (o : D.Orientation) (c : D.Crossing)

/-- The smoothing of a crossing that respects an orientation of the diagram carries an induced
orientation. -/
theorem exists_isInduced :
    ∃ o' : (D.resolve c (D.orientedState o c)).Orientation,
      o.IsInduced c (D.orientedState o c) o' :=
  ⟨⟨fun x => o.out (D.resolveDart c (D.orientedState o c) x),
      fun x => by
        rw [D.resolveDart_edge c (D.orientedState o c) x]
        exact D.out_resolveEdge_orientedState o c _,
      fun x => o.out_opp (D.resolveDart c (D.orientedState o c) x),
      fun i => if h : i.1 < D.loops then o.loopDir ⟨i.1, h⟩
        else o.out (D.resolveLoopDart c (D.orientedState o c) (i.1 - D.loops))⟩,
    fun _ => rfl, fun _ h _ => dif_pos h, fun j _ =>
      (dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans (by rw [Nat.add_sub_cancel_left])⟩

end PD

end FurtherProofs.RationalSurgery.Diagram

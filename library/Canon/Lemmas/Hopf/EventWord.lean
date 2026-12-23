/-
The word of a list of events on a strand of a sliced diagram.
-/
import Canon.Lemmas.Diagram.SlicedScan
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The word of the events on a strand

The scan of a sliced diagram (`Diagram.Sliced.scan`) records the events along every strand.  In a
state sum over the representations of a Hopf algebra every event stands for an element of the
algebra: a leg of the R-matrix or of its inverse at a crossing, the pivotal element or its
inverse at an extremum run through from left to right, and the unit otherwise.  The antipode is
applied to the legs on a strand that runs downwards through the crossing.

## Main definitions

* `Hopf.legAt x f c`: the leg `x (f c)` of the crossing number `c`.
* `Hopf.evLit`: the element of an event.
* `Hopf.evWord`: the product of the elements of a list of events, later events to the left.
-/

namespace Hopf

open Diagram Diagram.Sliced

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The leg `x (f c)` of the crossing number `c`, where `f` gives the summation index of each of
the first `cnt` crossings; zero for other numbers. -/
def legAt {J : Type*} {cnt : ℕ} (x : J → A) (f : Fin cnt → J) (c : ℕ) : A :=
  if h : c < cnt then x (f ⟨c, h⟩) else 0

/-- The element of an event.  The crossing number `c` of a `crossPos` carries the legs `aP c` on
the strand from the bottom left to the top right and `bP c` on the other strand; that of a
`crossNeg` carries `aN c` on the strand from the bottom right to the top left and `bN c` on the
other one; the antipode is applied on a strand entered from above.  A maximum entered at its left
end carries `κ`, a minimum entered at its left end the antipode of `κ`; all other events carry
the unit. -/
def evLit (κ : A) (aP bP aN bN : ℕ → A) (ev : Event) : A :=
  match ev.2.1, ev.1.2.1, ev.2.2.1 with
  | Elementary.crossPos, false, 0 => aP ev.2.2.2
  | Elementary.crossPos, false, _ + 1 => bP ev.2.2.2
  | Elementary.crossPos, true, 0 => HopfAlgebra.antipode k (bP ev.2.2.2)
  | Elementary.crossPos, true, _ + 1 => HopfAlgebra.antipode k (aP ev.2.2.2)
  | Elementary.crossNeg, false, 0 => bN ev.2.2.2
  | Elementary.crossNeg, false, _ + 1 => aN ev.2.2.2
  | Elementary.crossNeg, true, 0 => HopfAlgebra.antipode k (aN ev.2.2.2)
  | Elementary.crossNeg, true, _ + 1 => HopfAlgebra.antipode k (bN ev.2.2.2)
  | Elementary.max, _, 0 => κ
  | Elementary.min, _, 0 => HopfAlgebra.antipode k κ
  | _, _, _ => 1

/-- The product of the elements of the events of a list, the element of a later event standing
to the left of that of an earlier one. -/
def evWord (κ : A) (aP bP aN bN : ℕ → A) (evs : List Event) : A :=
  (evs.reverse.map (evLit k κ aP bP aN bN)).prod

variable {k}

/-- The element of the first event stands to the right of the word of the later events. -/
theorem evWord_cons (κ : A) (aP bP aN bN : ℕ → A) (ev : Event) (l : List Event) :
    evWord k κ aP bP aN bN (ev :: l) = evWord k κ aP bP aN bN l * evLit k κ aP bP aN bN ev := by
  simp [evWord]

end Hopf

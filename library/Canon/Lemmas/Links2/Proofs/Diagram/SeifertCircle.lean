/-
The Seifert circle through an edge of a link diagram.
-/
import Canon.Lemmas.Diagram.Vogel.Reduction
import Canon.Published2.SeifertCircle

/-!
# The Seifert circle through an edge

The circle that the proof of Vogel's algorithm assigns to a dart of an oriented link diagram is the
official Seifert circle through the edge at this dart.

## Main results

* `Published2.Links.Diagram.seifertCircle_eq_through`: the circles are the same.
-/

open _root_.Diagram

namespace Published2.Links.Diagram

/-- **Seifert circles.**  For every oriented link diagram and every dart, the circle of the proofs
is the official Seifert circle through the edge at the dart. -/
theorem seifertCircle_eq_through (D : PD) (o : D.Orientation) (d : D.Dart) :
    D.seifertCircle o d = SeifertCircle.through D o d :=
  rfl

end Published2.Links.Diagram

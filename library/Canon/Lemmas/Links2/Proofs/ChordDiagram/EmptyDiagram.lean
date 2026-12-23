import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Published2.ChordSeries.EmptyDiagram

/-!
# The circle without chords

In the proofs `Canon.FiniteType.FramedChordSpace.circleOne`, the class of the circle without chords,
is the unit for connected sums.  It is the official class of the chord diagram without chords.

## Main statement

* `Published2.Links.ChordDiagram.ofFramed_circleOne`
-/

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

/-- The class of the circle without chords of the proofs is the official one, over every commutative
ring. -/
theorem ofFramed_circleOne {R : Type*} [CommRing R] :
    Space.ofFramed 1 0 R Canon.FiniteType.FramedChordSpace.circleOne = ChordSeries.emptyClass R 1 :=
  Space.ofFramed_circleOne.trans Space.one_eq_of

end Published2.Links.ChordDiagram

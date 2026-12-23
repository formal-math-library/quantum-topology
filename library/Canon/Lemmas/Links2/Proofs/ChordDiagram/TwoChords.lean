import Canon.Lemmas.Links2.Proofs.ChordDiagram.Crossed

/-!
# The word of two crossed chords

The proofs give chord diagrams by words, and two crossed chords on a circle by the word `0 1 0 1`,
`Canon.FiniteType.TwoChords.crossed`.  The words of the official diagram
`Published2.CrossedChords.crossed` are this one and those equivalent to it.
-/

open Canon.FiniteType (Skeleton ChordWord)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

/-- A word of two chords on the circle describes the official diagram of two crossed chords exactly
when it describes the same diagram as `Canon.FiniteType.TwoChords.crossed`. -/
theorem ofOther_mk_eq_crossed_iff (w : ChordWord Skeleton.circle (Fin 2)) :
    OnCircles.ofOther (Canon.FiniteType.ChordDiagram.mk w) = CrossedChords.crossed ↔
      Canon.FiniteType.ChordDiagram.mk w =
        Canon.FiniteType.ChordDiagram.mk Canon.FiniteType.TwoChords.crossed := by
  rw [← ofOther_crossedChords, OnCircles.ofOther_injective.eq_iff]
  rfl

end Published2.Links.ChordDiagram

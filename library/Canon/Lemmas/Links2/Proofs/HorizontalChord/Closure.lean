import Canon.Lemmas.Links2.Proofs.ChordDiagram.ClosingSeries
import Canon.Lemmas.Links2.Proofs.ChordDiagram.ForgetFraming
import Canon.Lemmas.Links2.Proofs.HorizontalChord.ChordAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.HorizontalLoop

/-!
# Closing horizontal chord diagrams along a loop

The proofs close horizontal chord diagrams on strands to unframed chord diagrams on a circle, along
a loop that runs through each strand once, upwards or downwards.  This is the official closing map
of the same loop, followed by the projection to unframed diagrams.

## Main results

* `Published2.Links.HorizontalChord.unframedSumEquiv_glue`: combinations of diagrams.
* `Published2.Links.HorizontalChord.unframedSeriesEquiv_glueSeries`: series of diagrams.
-/

namespace Published2.Links.HorizontalChord

open Canon.FiniteType (StrandLoop)

variable {R : Type*} [CommRing R] {m : ℕ} (L : StrandLoop m)

/-- A loop of the proofs through the strands as an official way to join them into one circle. -/
def closingPattern : ClosingPattern (Fin m) 1 :=
  ⟨L.path, L.isGluing_path⟩

/-- **Closing along a loop agrees**, for every combination of horizontal chord diagrams. -/
theorem unframedSumEquiv_glue (x : Canon.HorizontalChordAlgebra R m) :
    CircleAlgebra.unframedSumEquiv R (L.glue x) =
      ChordSeries.unframe R 1 ((closingPattern L).closure R
        (HorizontalChords.toChordAlgebra R m (ChordDiagram.horizontalEquiv R m x))) := by
  rw [← Canon.FiniteType.ChordSum.glueUnframed_toChordAlgebra, ← chordSumEquiv_toChordAlgebra]
  exact (CircleAlgebra.unframedSumEquiv_unframe _).trans
    (congrArg _ (ChordClosure.sumEquiv_glueCircle L.isGluing_path _))

/-- **Closing along a loop agrees**, for every series of horizontal chord diagrams. -/
theorem unframedSeriesEquiv_glueSeries
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    CircleAlgebra.unframedSeriesEquiv R (L.glueSeries x) =
      ChordSeries.unframeSeries R 1 ((closingPattern L).closureSeries R
        (HorizontalChords.toCompletedChordAlgebra R m (seriesEquiv R m x))) := by
  rw [← Canon.FiniteType.ChordSeries.glueUnframed_toChordSeries, ← chordSeriesEquiv_toChordSeries]
  exact (CircleAlgebra.unframedSeriesEquiv_unframe _).trans
    (congrArg _ (ChordClosure.seriesEquiv_glueCircle L.isGluing_path _))

end Published2.Links.HorizontalChord

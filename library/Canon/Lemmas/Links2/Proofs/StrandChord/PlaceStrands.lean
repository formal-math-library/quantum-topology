/-
Placing chord diagrams on chosen strands.
-/
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Published2.StrandPlacement

/-!
# Chord diagrams on chosen strands

The proofs move the strands of a chord diagram along an injection and add strands without chords:
`extendStrands`, for diagrams, for their classes modulo the four-term relations and for series.
These are the official operations `Published2.StrandPlacement.placeDiagram`, `place` and
`placeSeries`, for every injection of numbered strands.

## Main statements

* `Published2.Links.StrandWords.ofOther_extendStrands_official`: the operation on diagrams.
* `Published2.Links.StrandWords.ofFramed_extendStrands_official`: on classes of diagrams.
* `Published2.Links.StrandWords.chordSeriesEquiv_extendStrands_official`: on series.
-/

noncomputable section

namespace Published2.Links.StrandWords

open Canon.FiniteType (Skeleton FramedChordSpace ChordSeries)

variable {m m' n : ℕ} (e : Fin m ↪ Fin m')

/-- Moving the strands of a chord diagram of the proofs along an injection `e` of strands places the
official diagram on the strands `e i`. -/
theorem ofOther_extendStrands_official
    (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n) :
    ofOther (D.extendStrands e) = StrandPlacement.placeDiagram e (ofOther D) :=
  ofOther_extendStrands e D

variable (R : Type*) [CommRing R]

/-- Moving the strands of combinations of chord diagrams of the proofs, modulo the four-term
relations, along an injection `e` of strands is the official map that places them on the strands
`e i`. -/
theorem ofFramed_extendStrands_official (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramed R m' n (FramedChordSpace.extendStrands e x) =
      StrandPlacement.place R e (ofFramed R m n x) :=
  ofFramed_extendStrands R e (Function.partialInv_left e.injective)
    (fun j s => (e.injective.isPartialInv s j).1) x

variable {R}

/-- Moving the strands of series of chord diagrams of the proofs along an injection `e` of strands
is the official map that places them on the strands `e i`. -/
theorem chordSeriesEquiv_extendStrands_official (x : ChordSeries R m) :
    chordSeriesEquiv R m' (ChordSeries.extendStrands e x) =
      StrandPlacement.placeSeries R e (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_extendStrands e (Function.partialInv_left e.injective)
    (fun j s => (e.injective.isPartialInv s j).1) x

end Published2.Links.StrandWords

import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle
import Canon.Published2.ChordSeries.TrivialSeries

/-!
# The trivial series of chord diagrams

The chord diagram without chords on a circle, and the series of unframed chord diagrams whose only
term is that diagram, are in the proofs the official ones for one circle.
-/

open Canon.FiniteType (Skeleton ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

/-- The chord diagram without chords on a circle of the proofs is the official one for one
circle. -/
theorem ofOther_noChords :
    OnCircles.ofOther Canon.Kontsevich.noChords = ChordSeries.emptyDiagram 1 :=
  OnCircles.ofOther_mk_eq _ _ Fin.val Fin.val_injective (by decide)

/-- The trivial series of unframed chord diagrams of the proofs, with coefficients in the complex
numbers, is the official one for one circle. -/
theorem unframedSeriesEquiv_trivialSeries :
    unframedSeriesEquiv (k := 1) Canon.Kontsevich.trivialSeries =
      ChordSeries.trivialSeries ℂ 1 := by
  refine funext fun m ↦ Subtype.ext ?_
  cases m with
  | zero => exact (coe_unframedEquiv_ofDiagram 1 0 ℂ _).trans (by rw [ofOther_noChords]; rfl)
  | succ m => exact congrArg Subtype.val (map_zero (unframedEquiv 1 (m + 1) ℂ))

end Published2.Links.ChordDiagram

import Canon.Lemmas.Links2.Proofs.HorizontalChord.Antipode
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandLoop
import Canon.Published2.HorizontalChords

/-!
# Horizontal chord diagrams among all chord diagrams

The proofs have a homomorphism from their algebra of horizontal chord diagrams to their algebra of
all chord diagrams on the same strands, and one between the algebras of series.  Along the
isomorphisms with the official algebras they are the official homomorphisms
`Published2.HorizontalChords.toChordAlgebra` and `toCompletedChordAlgebra`.

## Main results

* `Published2.Links.HorizontalChord.chordSumEquiv_toChordAlgebra`: for combinations of diagrams.
* `Published2.Links.HorizontalChord.chordSeriesEquiv_toChordSeries`: for series.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram StrandWords Published2.Links.ChordDiagram

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The homomorphism of the proofs from horizontal to all chord diagrams is the official one. -/
theorem chordSumEquiv_toChordAlgebra (x : Canon.HorizontalChordAlgebra R m) :
    chordSumEquiv R m (Canon.FiniteType.toChordAlgebra x) =
      HorizontalChords.toChordAlgebra R m (horizontalEquiv R m x) := by
  let f : Canon.HorizontalChordAlgebra R m →ₐ[R] StrandChord.ChordAlgebra R (Fin m) :=
    (chordSumEquiv R m).toAlgHom.comp Canon.FiniteType.toChordAlgebra
  let g : Canon.HorizontalChordAlgebra R m →ₐ[R] StrandChord.ChordAlgebra R (Fin m) :=
    (HorizontalChords.toChordAlgebra R m).comp (horizontalEquiv R m).toAlgHom
  refine DFunLike.congr_fun (f := f) (g := g)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => ?_) x
  by_cases h : i = j
  · rw [h, Canon.chord_self, map_zero, map_zero]
  · have h1 : f (Canon.chord i j) = StrandChord.LinesAlgebra.omega R i j :=
      (congrArg _ (Canon.HorizontalChordAlgebra.lift_chord _ _ i j)).trans
        (StrandLoop.chordSumEquiv_horizontalChord h)
    have h2 : HorizontalChords.toChordAlgebra R m (HorizontalAlgebra.chord R i j h) =
        StrandChord.LinesAlgebra.omega R i j := HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h
    exact h1.trans (h2.symm.trans (congrArg _ (horizontalEquiv_chord R h).symm))

/-- The homomorphism of the proofs from series of horizontal chord diagrams to series of all chord
diagrams is the official one. -/
theorem chordSeriesEquiv_toChordSeries
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    chordSeriesEquiv R m (Canon.FiniteType.toChordSeries x) =
      HorizontalChords.toCompletedChordAlgebra R m (seriesEquiv R m x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [HorizontalChords.toCompletedChordAlgebra, GradedCompletion.component_map, seriesEquiv,
    Completion.component_equiv, ← chordSumEquiv_toChordAlgebra, chordSeriesEquiv,
    Completion.component_equiv]
  exact congrArg _ (Canon.GradedCompletion.component_map ..)

end Published2.Links.HorizontalChord

import Canon.Lemmas.Links2.Proofs.HorizontalChord.ChordAlgebra
import Canon.Lemmas.Links2.Proofs.HorizontalChord.MapsOut
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations

/-!
# Renaming the strands of a horizontal chord diagram

The proofs on the universal invariant of braids rename the strands of a series of horizontal chord
diagrams along a permutation (`Canon.FiniteType.StrandBlocks.relabel`).  This is the official
homomorphism given by the inverse permutation as a map of strands.  As a series of chord diagrams it
is permuted by the official operation `StrandChord.CompletedChordAlgebra.permute`.

## Main results

* `Published2.Links.HorizontalChord.seriesEquiv_relabel_eq_strandMap`
* `Published2.Links.HorizontalChord.toCompletedChordAlgebra_relabel`
-/

namespace Published2.Links.HorizontalChord

open Canon.FiniteType.StrandBlocks (relabel)
open StrandWords

/-- **Renaming the strands** of a series of horizontal chord diagrams is the official homomorphism
that puts the strand `s i` over the strand `i`. -/
theorem seriesEquiv_relabel_eq_strandMap (R : Type*) [CommRing R] {m : ℕ} (s : Equiv.Perm (Fin m))
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    seriesEquiv R m (relabel s x) =
      HorizontalStrandMap.strandMapSeries R (fun c => some (s.symm c)) (seriesEquiv R m x) :=
  seriesEquiv_strandMapSeries R _ x

/-- As a series of chord diagrams, a series of horizontal chord diagrams with renamed strands is its
official permutation. -/
theorem toCompletedChordAlgebra_relabel {R : Type*} [CommRing R] {m : ℕ} (s : Equiv.Perm (Fin m))
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    HorizontalChords.toCompletedChordAlgebra R m (seriesEquiv R m (relabel s x)) =
      StrandChord.CompletedChordAlgebra.permute R s
        (HorizontalChords.toCompletedChordAlgebra R m (seriesEquiv R m x)) := by
  rw [← chordSeriesEquiv_toChordSeries, ← chordSeriesEquiv_toChordSeries,
    ← chordSeriesEquiv_permuteStrands]
  refine congrArg _ (Canon.FiniteType.extendStrands_toChordSeries s.toEmbedding
    (fun c => some (s.symm c)) (fun a i => ?_) x).symm
  rw [Option.some.injEq, Equiv.symm_apply_eq, eq_comm]
  rfl

end Published2.Links.HorizontalChord

/-
Series of chord diagrams placed on clusters of strands, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Lemmas.StrandChord.PullComp
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Published2.StrandCabling

/-!
# Chord diagrams on clusters of strands

The proofs place a series of chord diagrams on `k` strands on clusters of strands: a map `f` gives
every new strand `a` the number `f a` of its cluster, and the strands with the number `k` are bare.
This is the official cabling operation.

## Main statements

* `Published2.Links.StrandClusters.chordSeriesEquiv_onClusters`: the two operations agree.
-/

open Canon.FiniteType (ChordSeries)
open Published2.Links.StrandWords (chordSeriesEquiv chordSeriesEquiv_extendStrands
  chordSeriesEquiv_pullStrands)

namespace Published2.Links.StrandClusters

/-- The cluster of a strand, and none for a bare strand with the number `k`. -/
def cluster {N k : ℕ} (f : Fin N → Fin (k + 1)) (a : Fin N) : Option (Fin k) :=
  Fin.lastCases none some (f a)

/-- **A series of chord diagrams placed on clusters of strands** is its official cabling, for all
clusters and over every commutative ring. -/
theorem chordSeriesEquiv_onClusters {R : Type*} [CommRing R] {N k : ℕ} (f : Fin N → Fin (k + 1))
    (x : ChordSeries R k) :
    chordSeriesEquiv R N (ChordSeries.onClusters f x) =
      Published2.StrandCabling.cabling R (cluster f) (chordSeriesEquiv R k x) := by
  have h : chordSeriesEquiv R (k + 1) (ChordSeries.extendStrands Fin.castSuccEmb x) =
      StrandChord.CompletedChordAlgebra.pull R (Fin.lastCases none some)
        (chordSeriesEquiv R k x) := by
    refine chordSeriesEquiv_extendStrands _ (fun s => Fin.lastCases_castSucc s) (fun j s h => ?_) x
    induction j using Fin.lastCases with
    | last => exact absurd (Fin.lastCases_last.symm.trans h) nofun
    | cast i =>
      exact congrArg _ (Option.some_injective _ ((Fin.lastCases_castSucc i).symm.trans h)).symm
  refine (chordSeriesEquiv_pullStrands f _).trans ((congrArg _ h).trans ?_)
  exact StrandChord.CompletedChordAlgebra.pull_pull R _ _ _

end Published2.Links.StrandClusters

/-
The coboundary of chord diagrams on strands in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandSystem
import Canon.Published2.ChordAssociator.Coboundary

/-!
# The coboundary on chord diagrams on strands

The proofs define the coboundary from two strands to three for every system of modules with
substitutions of strands.  For the system of the framed chord diagrams with `n` chords on strands it
is the official coboundary on chord diagrams.

## Main results

* `Published2.Links.StrandWords.ofFramedCompleted_coboundary`: the two coboundaries agree.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord
open Canon.FiniteType (Skeleton FramedChordSpace)

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Adding a bare strand along the injection that skips the place `i`. -/
theorem ofFramedCompleted_addStrand (i : Fin (m + 1)) {e : Fin m ↪ Fin (m + 1)}
    (he : ∀ s, e s = i.succAbove s) (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofFramedCompleted R (m + 1) n (FramedChordSpace.extendStrands e x) =
      CompletedChordAlgebra.addStrand R i (ofFramedCompleted R m n x) := by
  refine ofFramedCompleted_eq (ofFramed_extendStrands R e (fun s => ?_) fun j s h => ?_) x
  · rw [he, Fin.insertNth_apply_succAbove]
  · induction j using Fin.succAboveCases i with
    | x => simp at h
    | p j =>
      rw [Fin.insertNth_apply_succAbove] at h
      rw [he, Option.some_injective _ h]

/-- **The coboundaries agree.**  For framed chord diagrams with `n` chords on two strands the
coboundary of the proofs, in the system of all framed chord diagrams with `n` chords on strands, is
the official coboundary from two to three strands. -/
theorem ofFramedCompleted_coboundary (x : FramedChordSpace R (Skeleton.strands 2) n) :
    ofFramedCompleted R 3 n ((FramedChordSpace.strandSystem R n).coboundary x) =
      ChordAssociator.coboundary R 2 (ofFramedCompleted R 2 n x) := by
  have h0 := ofFramedCompleted_addStrand (0 : Fin 3) (e := Fin.succEmb 2)
    (fun s => (Fin.succAbove_zero_apply s).symm) x
  have h1 := ofFramedCompleted_addStrand (Fin.last 2) (e := Fin.castSuccEmb)
    (fun s => (Fin.succAbove_last_apply s).symm) x
  have hd : ∀ i : Fin 2, ofFramedCompleted R 3 n ((FramedChordSpace.strandSystem R n).double i x) =
      CompletedChordAlgebra.double R i (ofFramedCompleted R 2 n x) := fun i =>
    (congrArg _ (FramedChordSpace.strandSystem_pull _ x)).trans
      (ofFramedCompleted_eq (ofFramed_pullStrands R i.predAbove) x)
  simp only [Canon.FiniteType.StrandSystem.coboundary, LinearMap.sub_apply, LinearMap.add_apply,
    map_sub, map_add, hd, FramedChordSpace.strandSystem_extend, h0, h1,
    ChordAssociator.coboundary, Fin.sum_univ_two, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    ChordAssociator.idTensor, ChordAssociator.tensorId, pow_succ, pow_zero, mul_neg,
    mul_one, neg_neg, neg_smul, one_smul, Fin.val_zero, Fin.val_one]
  abel

end Published2.Links.StrandWords

end

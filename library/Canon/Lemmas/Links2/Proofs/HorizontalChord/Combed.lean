/-
The last strand of horizontal chord diagrams, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Combed
import Canon.Published2.CombedChords

/-!
# The last strand of horizontal chord diagrams

Along the isomorphism of the two algebras of horizontal chord diagrams four constructions of the
proofs are the official ones: adding a last strand without chords, removing the last strand, the
derivations of the free algebra that belong to the chords, and the action of the chords on `n + 1`
strands on the free algebra in `n` variables.

## Main results

* `Published2.Links.HorizontalChord.horizontalEquiv_addLast`: adding a strand.
* `Published2.Links.HorizontalChord.horizontalEquiv_forgetLast`: removing a strand.
* `Published2.Links.HorizontalChord.chordDerivation_eq`: the derivations.
* `Published2.Links.HorizontalChord.lift_lastStrandAction`: the action on the free algebra.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram Published2.Links.ChordDiagram Canon.HorizontalChordAlgebra

variable (R : Type*) [CommRing R] {n : ℕ}

/-- **Adding a last strand** without chords is the official map, for all combinations of horizontal
chord diagrams. -/
theorem horizontalEquiv_addLast (x : Canon.HorizontalChordAlgebra R n) :
    horizontalEquiv R (n + 1) (Canon.addLast R n x) =
      CombedChords.addStrand R n (horizontalEquiv R n x) := by
  refine DFunLike.congr_fun (f := (horizontalEquiv R (n + 1)).toAlgHom.comp (Canon.addLast R n))
    (g := (CombedChords.addStrand R n).comp (horizontalEquiv R n).toAlgHom)
    (algHom_ext fun i j => ?_) x
  change horizontalEquiv R (n + 1) (Canon.addLast R n (Canon.chord i j)) =
    HorizontalAlgebra.inclSucc R n (horizontalEquiv R n (Canon.chord i j))
  by_cases h : i = j
  · simp [h]
  · rw [Canon.addLast_chord, horizontalEquiv_chord R h, horizontalEquiv_chord R
      ((Fin.castSucc_injective n).ne h), HorizontalAlgebra.inclSucc_chord]

/-- **Removing the last strand** is the official map, for all combinations of horizontal chord
diagrams. -/
theorem horizontalEquiv_forgetLast (x : Canon.HorizontalChordAlgebra R (n + 1)) :
    horizontalEquiv R n (Canon.forgetLast R n x) =
      CombedChords.removeStrand R n (horizontalEquiv R (n + 1) x) := by
  refine DFunLike.congr_fun (f := (horizontalEquiv R n).toAlgHom.comp (Canon.forgetLast R n))
    (g := (CombedChords.removeStrand R n).comp (horizontalEquiv R (n + 1)).toAlgHom)
    (algHom_ext fun i j => ?_) x
  change horizontalEquiv R n (Canon.forgetLast R n (Canon.chord i j)) =
    HorizontalAlgebra.restrict R Fin.castSucc (Fin.castSucc_injective n)
      (horizontalEquiv R (n + 1) (Canon.chord i j))
  by_cases h : i = j
  · simp [h]
  have hlast : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
    rintro ⟨a, ha⟩
    exact (Fin.castSucc_lt_last a).ne ha
  rw [horizontalEquiv_chord R h]
  obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · rw [Canon.forgetLast_chord, HorizontalAlgebra.restrict_chord,
        horizontalEquiv_chord R fun e => h (congrArg _ e)]
    · rw [Canon.forgetLast_chord_last, map_zero,
        HorizontalAlgebra.restrict_chord_of_notMem _ _ _ _ _ (Or.inr hlast)]
  · rw [Canon.chord_comm, Canon.forgetLast_chord_last, map_zero,
      HorizontalAlgebra.restrict_chord_of_notMem _ _ _ _ _ (Or.inl hlast)]

/-- **The derivation attached to a chord** is the official one, for any two strands. -/
theorem chordDerivation_eq (i j : Fin n) :
    Canon.chordDerivation i j = CombedChords.chordDerivation R i j := by
  have h1 : HorizontalAlgebra.strandDerivation R i j 1 = 0 := by
    simpa using HorizontalAlgebra.strandDerivation_mul (k := R) i j 1 1
  refine Canon.derivation_ext (Canon.chordDerivation_mul i j)
    (fun v w => (HorizontalAlgebra.strandDerivation_mul i j v w).trans (add_comm _ _))
    (fun r => (Canon.chordDerivation_algebraMap i j r).trans ?_)
    (fun c => (Canon.chordDerivation_ι i j c).trans
      (HorizontalAlgebra.strandDerivation_ι i j c).symm)
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  exact (smul_eq_zero_of_right r h1).symm

/-- **The action on the free algebra.** The operators by which the proofs let the chords on `n + 1`
strands act on the free algebra in `n` variables are the values at the chords of the official
representation, so that the two representations agree on all combinations of horizontal chord
diagrams. -/
theorem lift_lastStrandAction (x : Canon.HorizontalChordAlgebra R (n + 1)) :
    lift Canon.lastStrandAction Canon.isInfinitesimalBraidFamily_lastStrandAction x =
      CombedChords.lastStrandAction R n (horizontalEquiv R (n + 1) x) := by
  refine DFunLike.congr_fun (g := (CombedChords.lastStrandAction R n).comp
    (horizontalEquiv R (n + 1)).toAlgHom) (algHom_ext fun i j => ?_) x
  rw [lift_chord]
  change _ = CombedChords.lastStrandAction R n (horizontalEquiv R (n + 1) (Canon.chord i j))
  by_cases h : i = j
  · rw [h, Canon.chord_self, map_zero, map_zero,
      Canon.isInfinitesimalBraidFamily_lastStrandAction.diag]
  rw [horizontalEquiv_chord R h]
  obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · rw [CombedChords.lastStrandAction_chord_castSucc, ← chordDerivation_eq]
      simp [Canon.lastStrandAction, show i ≠ j from fun e => h (congrArg _ e)]
    · rw [CombedChords.lastStrandAction_chord_last]
      simp [Canon.lastStrandAction]
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h)
    rw [HorizontalAlgebra.chord_comm, CombedChords.lastStrandAction_chord_last]
    simp [Canon.lastStrandAction]

end Published2.Links.HorizontalChord

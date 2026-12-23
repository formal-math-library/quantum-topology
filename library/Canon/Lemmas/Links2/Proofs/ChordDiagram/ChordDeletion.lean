import Canon.Lemmas.Links2.ChordDeletion
import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Deletion

/-!
# Deleting one chord

The proofs delete one chord of a chord diagram on a circle in all ways, on diagrams and on the
algebra of framed chord diagrams. Under the isomorphism of this algebra with the official one,
`Published2.Links.CircleAlgebra.sumEquiv`, this is the official operator that omits one chord.

## Main statements

* `Published2.Links.CircleAlgebra.sumEquiv_deletion`: the sums of the diagrams without one chord.
* `Published2.Links.CircleAlgebra.sumEquiv_chordDeletion`: the operators.
-/

noncomputable section

namespace Published2.Links.CircleAlgebra

open Canon.FiniteType (Skeleton FramedChordSpace ChordWord CircleChordSum subElem subList)
open _root_.ChordDiagram

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The class of the chords in `J` of a chord word is the official class of its code with only the
letters of `J` kept. -/
theorem sumEquiv_subElem (w : ChordWord Skeleton.circle (Fin n)) (J : Finset (Fin n)) :
    sumEquiv R (subElem R (w.word (.inl 0)) J) =
      Space.ofWords R (restrict (otherWords (k := 1) w) (J.map Fin.valEmbedding)) := by
  have hw : ∀ a, (w.word (.inl 0)).count a = 2 := fun a => by simpa using w.count_eq_two a
  refine (DirectSum.toModule_lof R J.card _).trans ?_
  refine (Space.ofFramed_classOf 1 J.card R (Fintype.card_coe J) (fun a => ?_)
    (f := fun a => ((a : Fin n) : ℕ)) (Fin.val_injective.comp Subtype.val_injective)).trans ?_
  · rw [sum_circles, Fin.sum_univ_one, Canon.FiniteType.count_subList]
    exact hw a
  · refine congrArg _ (funext fun c => ?_)
    obtain rfl := Subsingleton.elim c 0
    rw [restrict, otherWords, List.filter_map, ← Function.comp_def Fin.val Subtype.val,
      ← List.map_map, Canon.FiniteType.map_subtype_subList]
    refine congrArg _ (List.filter_congr fun a _ => ?_)
    simp [Fin.val_inj]

/-- **Deleting one chord of a diagram.** The sum of the diagrams without one chord, in the sense of
the proofs, is the official one. -/
theorem sumEquiv_deletion (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    sumEquiv R (D.deletion R) = ChordDeletion.deletionSum R 1 (OnCircles.ofOther (k := 1) D) := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have hS : (flat (otherWords (k := 1) w)).toFinset =
      (Finset.univ : Finset (Fin n)).map Fin.valEmbedding := by
    ext a
    simp [mem_flat_otherWords]
  rw [OnCircles.ofOther_mk, ← ChordDeletion.chordDeletion_of, ← Space.ofWords_of_isCode,
    ChordDeletion.chordDeletion_one_ofWords R (isCode_otherWords w), hS, Finset.sum_map]
  refine (map_sum (sumEquiv R) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [← Finset.map_erase]
  exact sumEquiv_subElem R w _

/-- **The chord deletion operator** of the proofs is the official one that omits one chord. -/
theorem sumEquiv_chordDeletion (x : CircleChordSum R) :
    sumEquiv R (CircleChordSum.chordDeletion x) =
      ChordDeletion.chordDeletion R 1 1 (sumEquiv R x) := by
  refine LinearMap.congr_fun (f := (sumEquiv R).toLinearMap ∘ₗ CircleChordSum.chordDeletion)
    (g := ChordDeletion.chordDeletion R 1 1 ∘ₗ (sumEquiv R).toLinearMap)
    (DirectSum.linearMap_ext R fun n => FramedChordSpace.linearMap_ext fun D => ?_) x
  have h : CircleChordSum.chordDeletion (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n
      (FramedChordSpace.ofDiagram R D)) = D.deletion R := by
    rw [CircleChordSum.chordDeletion, DirectSum.toModule_lof, FramedChordSpace.lift_ofDiagram]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [h, sumEquiv_deletion, sumEquiv_ofDiagram, ChordDeletion.chordDeletion_of]

end Published2.Links.CircleAlgebra

/-
The two ways to reverse circles of chord diagrams agree.
-/
import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Lemmas.Links2.ChordReversal
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.ChordSpace

/-!
# Reversing circles of chord diagrams

The proofs on finite type invariants run some components of the skeleton of a chord diagram
backwards, with a sign for each end of a chord on them.  When the skeleton consists of circles, this
is the official orientation-reversal map, modulo the four-term relations and also modulo the
one-term relations.

## Main results

* `Published2.Links.ChordDiagram.ofFramed_reverse`
* `Published2.Links.ChordDiagram.ofUnframed_reverse`
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram Published2.ChordReversal

variable {k n : ℕ} (r : (Skeleton.circles k).Component → Bool)

/-- The circles that are reversed. -/
abbrev reversedCircles : Finset (Fin k) := Finset.univ.filter fun c => r (.inl c)

/-- The same words are read backwards. -/
theorem otherWords_reverseAt (w : ChordWord (Skeleton.circles k) (Fin n)) :
    otherWords (w.reverseAt r) = reverseOn (reversedCircles r) (otherWords w) := by
  funext c
  simp only [otherWords, ChordWord.reverseAt, Canon.FiniteType.ChordWord.reverseWords, reverseOn,
    reversedCircles, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-- The signs are the same. -/
theorem endsSign_eq (R : Type*) [CommRing R] (w : ChordWord (Skeleton.circles k) (Fin n)) :
    Canon.FiniteType.ChordWord.endsSign R r w.word =
      (-1) ^ ∑ c ∈ reversedCircles r, (otherWords w c).length := by
  rw [sign_eq_prod, Canon.FiniteType.ChordWord.endsSign]
  refine (Fintype.prod_sum_type _).trans ?_
  simp [otherWords]

/-- **Reversals agree** modulo the four-term relations: for every family of circles, every number of
chords and every commutative ring, the map of the proofs is the official one. -/
theorem ofFramed_reverse (R : Type*) [CommRing R] (x : FramedChordSpace R (Skeleton.circles k) n) :
    Space.ofFramed k n R (FramedChordSpace.reverse r x) =
      reversal R (reversedCircles r) (Space.ofFramed k n R x) := by
  refine LinearMap.congr_fun (f := Space.ofFramed k n R ∘ₗ FramedChordSpace.reverse r)
    (g := reversal R (reversedCircles r) ∘ₗ Space.ofFramed k n R)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, FramedChordSpace.reverse_ofDiagram, map_smul,
    Space.ofFramed_ofDiagram, Space.ofFramed_ofDiagram, OnCircles.ofOther_mk, OnCircles.ofOther_mk,
    reversal_of_mk, endsSign_eq]
  simp only [otherWords_reverseAt]

/-- **Reversals agree** modulo the four-term and the one-term relations. -/
theorem ofUnframed_reverse (R : Type*) [CommRing R] (x : ChordSpace R (Skeleton.circles k) n) :
    Space.ofUnframed k n R (ChordSpace.reverse r x) =
      reducedReversal R (reversedCircles r) (Space.ofUnframed k n R x) := by
  refine LinearMap.congr_fun (f := Space.ofUnframed k n R ∘ₗ ChordSpace.reverse r)
    (g := reducedReversal R (reversedCircles r) ∘ₗ Space.ofUnframed k n R)
    (ChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ChordSpace.reverse_ofDiagram, map_smul,
    Space.ofUnframed_ofDiagram, Space.ofUnframed_ofDiagram, OnCircles.ofOther_mk,
    OnCircles.ofOther_mk, ← Space.toReduced_of, ← Space.toReduced_of, reducedReversal_toReduced,
    reversal_of_mk, map_smul, endsSign_eq]
  simp only [otherWords_reverseAt]

end Published2.Links.ChordDiagram

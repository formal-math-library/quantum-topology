import Canon.Bridge.Proofs.ChordDiagram.Deframe
import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Circle
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic

/-!
# The deframing of chord diagrams on strands

Closing each of `m` strands into a circle sends the deframing of a chord diagram on the strands to
the value of the deframing operator at the closed diagram. On one strand, where closing up is an
isomorphism, this is the deframing projector of the algebra of chord diagrams on a circle.

## Main results

* `Published3.Links.StrandDeframing.ofFramed_glue_shortenedSum`: the agreement on `m` strands.
* `Published3.Links.StrandDeframing.ofFramed_closeUpEquiv_shortenedSum`: the agreement with the
  deframing projector, on one strand.
-/

noncomputable section

namespace Published3.Links.StrandDeframing

open ChordDiagram
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace)
open Canon.FiniteType.Gluing (IsGluing)

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- To close every strand into a circle of its own is a gluing. -/
theorem isGluing_closing (m : ℕ) : IsGluing fun c : Fin m => [(c, true)] := fun s => by
  simp [List.count_singleton]

/-- The word on circles got by closing every strand into a circle. -/
def closing (w : ChordWord (Skeleton.strands m) (Fin n)) :
    ChordWord (Skeleton.circles m) (Fin n) where
  word := Sum.elim (fun c => w.word (.inr c)) fun c => c.elim0
  count_eq_two a := by
    rw [← w.count_eq_two a]
    simp

/-- Closing every strand into a circle leaves the words of a chord diagram as they are. -/
theorem glue_closing_classOf {v : (Skeleton.strands m).Component → List (Fin n)}
    (hv : ∀ a, ∑ c, (v c).count a = 2) :
    FramedChordSpace.glue (isGluing_closing m) (ChordWord.classOf R n v) =
      ChordWord.classOf R n (Sum.elim (fun c => v (.inr c)) fun c => c.elim0 :
        (Skeleton.circles m).Component → List (Fin n)) := by
  have h := ChordWord.classOf_word_fin (R := R) ⟨v, hv⟩
  refine (congrArg _ h).trans ((FramedChordSpace.glue_ofDiagram_mk _ _).trans ?_)
  simp [Canon.FiniteType.Gluing.glueClass, Canon.FiniteType.Gluing.glueSign,
    Canon.FiniteType.Gluing.glueWord, Canon.FiniteType.Gluing.piece]

/-- Closing every strand into a circle sends the deframing on strands to the deframing on
circles. -/
theorem glue_closing_shortenedSum (w : ChordWord (Skeleton.strands m) (Fin n)) :
    FramedChordSpace.glue (isGluing_closing m) (ChordWord.shortenedSum R w.word) =
      ChordSpace.deframeOnComponents (ChordSpace.ofDiagram R (.mk (closing w))) := by
  rw [ChordSpace.deframeOnComponents_ofDiagram]
  show _ = ∑ J : Finset (Fin n), ChordWord.shrinkTerm R n J (closing w).word
  rw [ChordWord.shortenedSum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hs : ChordWord.selfChords (closing w).word = ChordWord.selfChords w.word :=
    Finset.filter_congr fun a _ => by simp [closing]
  rw [ChordWord.shortenTerm, ChordWord.shrinkTerm, hs]
  split_ifs with h
  · rw [map_smul, ChordWord.classOf_shorten h w.count_eq_two, glue_closing_classOf fun b =>
      (ChordWord.count_shrink h (fun b _ => w.count_eq_two b) b).trans (w.count_eq_two b)]
    refine congrArg _ (congrArg _ (funext fun c => ?_))
    rcases c with c | c
    · rfl
    · exact c.elim0
  · rw [map_zero]

/-- **The deframing on strands is the deframing operator.** Closing every strand into a circle sends
the deframing of a chord diagram on `m` strands to the value of the deframing operator at the chord
diagram on `m` circles with the same words. -/
theorem ofFramed_glue_shortenedSum (w : ChordWord (Skeleton.strands m) (Fin n)) :
    Space.ofFramed m n R
        (FramedChordSpace.glue (isGluing_closing m) (ChordWord.shortenedSum R w.word)) =
      deframe R m (Space.of R (OnCircles.mk (fun c => (w.word (.inr c)).map Fin.val)
        (isCode_otherWords (closing w)))) := by
  rw [glue_closing_shortenedSum, ← unframedSection_toReduced, Space.toReduced_of,
    ← Space.unframedSection_ofUnframed, Space.ofUnframed_ofDiagram]
  rfl

/-- **The deframing on one strand is the deframing projector.** Under the isomorphism that closes
the line into the circle, the deframing of a chord diagram on one strand is the value of the
deframing projector at the chord diagram on the circle with the same word. -/
theorem ofFramed_closeUpEquiv_shortenedSum (w : ChordWord Skeleton.interval (Fin n)) :
    Space.ofFramed 1 n R (FramedChordSpace.closeUpEquiv (ChordWord.shortenedSum R w.word)) =
      deframingProjector R (Space.of R (OnCircles.mk (fun _ => (w.word (.inr 0)).map Fin.val)
        (isCode_otherWords w.closeUp))) := by
  rw [← ChordSpace.deframeOnComponents_strands, Canon.FiniteType.closeUpEquiv_deframeOnComponents,
    ← ChordSpace.deframeOnComponents_eq_deframe, deframingProjector_eq_deframe,
    ← unframedSection_toReduced, Space.toReduced_of]
  refine (Space.unframedSection_ofUnframed (k := 1) R _).symm.trans ?_
  rw [Space.ofUnframed_ofDiagram]
  rfl

end Published3.Links.StrandDeframing

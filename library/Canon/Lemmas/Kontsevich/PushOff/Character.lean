/-
The character of self-chords on the diagrams of words of chords.
-/
import Canon.Lemmas.Kontsevich.PushOff.Feet

/-!
# The character of self-chords on words

The deframing of a chord diagram is the convolution of the character of self-chords with the
identity. On the diagram of a word of chords this character is the product of its values on the
letters: minus the isolated chord on a strand for a letter with both feet on this strand, and zero
for the other letters.

## Main results

* `Kontsevich.PushOff.selfChordCharacter_wordFeet`: the character on the diagram of a word.
* `Kontsevich.PushOff.deframe_wordFeet`: the deframing of the diagram of a word by its shuffles.
-/

noncomputable section

namespace Kontsevich.PushOff

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace
open FurtherTheory.StringLinkIntegral Milnor Milnor.StringPicture stringLinkIntegral

variable {m a d : ℕ} {M : StringPicture m}

/-- The diagrams on `m` strands that commute with all diagrams. -/
abbrev Centre (m : ℕ) : Subalgebra ℂ (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :=
  Subalgebra.center ℂ (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))

/-- The character of self-chords on a diagram all of whose chords have both feet on one strand. -/
theorem selfChordCharacter_ofFeet {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (str : Fin d → Fin m) (h : ∀ f : Fin d × Bool, f ∈ W (str f.1)) :
    selfChordCharacter ℂ Set.univ (ofFeet W) =
      ((∏ j, -chordCenter ℂ (str j) : Centre m) :
        TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) := by
  classical
  have hmem : ∀ (f : Fin d × Bool) (i : Fin m), f ∈ W i ↔ str f.1 = i := fun f i =>
    ⟨fun hf => by_contra fun hne => hW.2.1 _ _ hne (h f) hf, fun e => e ▸ h f⟩
  have hself : (feetDiagram W hW).IsSelfChords Set.univ :=
    ⟨inferInstanceAs (IsEmpty (Fin 0)), fun i f hf =>
      ⟨Set.mem_univ i, (f.1, !f.2), (hmem _ _).2 ((hmem f i).1 hf), rfl⟩⟩
  have hnum : ∀ i, (feetDiagram W hW).numLegs i / 2 =
      (Finset.univ.filter fun j => str j = i).card := fun i => by
    have h1 : (W i).toFinset = (Finset.univ.filter fun j => str j = i) ×ˢ Finset.univ := by
      ext f
      simp [hmem]
    have h2 : (W i).length = ((Finset.univ.filter fun j => str j = i).card) * 2 := by
      rw [← List.toFinset_card_of_nodup (hW.1 i), h1, Finset.card_product, Finset.card_univ,
        Fintype.card_bool]
    exact (congrArg (· / 2) h2).trans (Nat.mul_div_cancel _ two_pos)
  rw [ofFeet, dif_pos hW, selfChordCharacter_of_of_isSelfChords ℂ hself, chordPower]
  refine congrArg _ ?_
  simp only [hnum]
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := str)]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_eq_pow_card fun j hj => by
    rw [(Finset.mem_filter.1 hj).2]).symm

/-- The character of self-chords vanishes on a diagram with a chord between two strands. -/
theorem selfChordCharacter_ofFeet_eq_zero {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {j : Fin d} {i i' : Fin m} (hi : (j, false) ∈ W i) (hi' : (j, true) ∈ W i') (hne : i ≠ i') :
    selfChordCharacter ℂ Set.univ (ofFeet W) = 0 := by
  rw [ofFeet, dif_pos hW]
  refine selfChordCharacter_of_of_not ℂ fun h => ?_
  obtain ⟨-, f, hf, hp⟩ := h.2 i (j, false) hi
  have e : f = (j, true) := (Sum.inr_injective hp).symm
  rw [e] at hf
  exact hW.2.1 _ _ hne hf hi'

/-- The value of a letter, a pair of edges, in the character of self-chords. -/
def letterValue (M : StringPicture m) (x : Fin M.c × Fin M.c) : Centre m :=
  if M.strand x.1 = M.strand x.2 then -chordCenter ℂ (M.strand x.1) else 0

/-- **The character of self-chords on the diagram of a word** is the product of its values on the
letters. -/
theorem selfChordCharacter_wordFeet (w : Fin d → Fin M.c × Fin M.c) :
    selfChordCharacter ℂ Set.univ (ofFeet (M.wordFeet w)) =
      ((∏ j, letterValue M (w j) : Centre m) :
        TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) := by
  by_cases h : ∀ j, M.strand (w j).1 = M.strand (w j).2
  · rw [selfChordCharacter_ofFeet (isFeetCode_wordFeet w) (fun j => M.strand (w j).1) fun f => ?_]
    · exact congrArg _ (Finset.prod_congr rfl fun j _ => (if_pos (h j)).symm)
    · rw [mem_wordFeet]
      obtain ⟨j, b⟩ := f
      cases b
      · rfl
      · exact (h j).symm
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),
      selfChordCharacter_ofFeet_eq_zero (isFeetCode_wordFeet w) (j := j) (mem_wordFeet.2 rfl)
        (mem_wordFeet.2 rfl) hj]
    rfl

/-- **The deframing of the diagram of a word.** It is the sum over the shuffles of the character
of self-chords of the first part of the word times the diagram of the second part. -/
theorem deframe_wordFeet (w : Fin d → Fin M.c × Fin M.c) :
    deframe ℂ Set.univ (ofFeet (M.wordFeet w)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ e ∈ shuffles p.1 p.2 d,
        ((∏ i, letterValue M (w (leftPlaces e i)) : Centre m) :
            TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) *
          ofFeet (M.wordFeet fun j => w (rightPlaces e j)) := by
  refine (splitMap_ofFeet (deframePairing ℂ Set.univ) (isFeetCode_wordFeet w)).trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e he => ?_)
  obtain ⟨h1, h2⟩ := mem_shuffles.mp he
  rw [keepFeet_wordFeet w _ h1, keepFeet_wordFeet w _ h2, deframePairing_apply,
    selfChordCharacter_wordFeet]

end Kontsevich.PushOff

end

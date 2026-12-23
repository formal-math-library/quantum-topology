/-
The words of discs cut at a letter.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.JoinedDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizBuildings

/-!
# Words cut at a letter

The word of a disc consists of what is before a letter, of this letter, and of what is after it.  So
the letters of a joint word are those of the discs, but for the chords where they hang.

## Main results

* `KnotContact.DiscCount.word_eq`: the word of a disc cut at a letter.
* `KnotContact.DiscKind.Count.LeftJoined.toAdd_wordDegree`,
  `KnotContact.DiscKind.Count.RightJoined.toAdd_wordDegree`: the degrees of joint words.
-/

open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

namespace DiscCount

variable {R X Y : Type} (C : DiscCount R X Y) {c : X} (D : C.disc c)
  (k : Fin (C.arity D))

/-- The word of a disc is cut at a letter. -/
theorem word_eq :
    C.word D = C.wordBefore D k * chordLetter (C.chord D k) * C.wordAfter D k := by
  rw [word, alternatingWord, wordBefore, wordAfter, ← List.prod_take_mul_prod_drop _ (k : ℕ),
    ← List.getElem_cons_drop (by simp), List.prod_cons, List.getElem_ofFn]
  simp only [mul_assoc, chordLetter]

/-- The word of a disc is cut at the last letter. -/
theorem word_eq_of_add_one (hk : (k : ℕ) + 1 = C.arity D) (h : C.arc D k.succ = 1) :
    C.word D = C.wordBefore D k * chordLetter (C.chord D k) := by
  rw [C.word_eq D k, wordAfter, List.drop_of_length_le (by rw [List.length_ofFn]; exact hk.ge), h,
    List.prod_nil, map_one, mul_one, mul_one]

/-- The word of a disc is cut at the first letter. -/
theorem word_eq_of_eq_zero (hk : (k : ℕ) = 0) (h : C.arc D 0 = 1) :
    C.word D = chordLetter (C.chord D k) * C.wordAfter D k := by
  rw [C.word_eq D k, wordBefore, hk, List.take_zero, h, List.prod_nil, map_one, mul_one, one_mul]

end DiscCount

namespace DiscKind.Count

variable {X : Type} {𝒟 : DiscKind X X} {𝒟₀ : DiscKind (X × X) X} {C : 𝒟.Count} {P : 𝒟₀.Count}
  {a : X × X} {w : ChordWord X} {m : ℤ} {M : Type*} [AddCommGroup M] {deg : X → M}

/-- The letters of the joint word of a disc on top at infinity and the disc below it. -/
theorem LeftJoined.toAdd_wordDegree (t : LeftJoined C P a w m) :
    toAdd (wordDegree deg w) + deg (𝒟.chord (C.disc t.1.top) t.1.letter) =
      ∑ i, deg (𝒟.chord (C.disc t.1.top) i) + ∑ i, deg (𝒟₀.chord (P.disc t.1.centre) i) := by
  obtain ⟨t, rfl, -⟩ := t
  have h1 := C.toDiscCount.toAdd_wordDegree_wordBefore deg t.top t.letter_add_one
  have h2 := toAdd_wordDegree_alternatingWord deg (P.arc t.centre) (𝒟₀.chord (P.disc t.centre))
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1 h2)
  change toAdd (wordDegree deg (C.toDiscCount.wordBefore t.top t.letter * _)) + _ = _
  rw [MonoidHom.map_mul, toAdd_mul, add_right_comm]
  rfl

/-- The letters of the joint word of a disc on top at the second positive puncture and the disc
below it. -/
theorem RightJoined.toAdd_wordDegree (t : RightJoined C P a w m) :
    toAdd (wordDegree deg w) + deg (𝒟.chord (C.disc t.1.top) t.1.letter) =
      ∑ i, deg (𝒟.chord (C.disc t.1.top) i) + ∑ i, deg (𝒟₀.chord (P.disc t.1.centre) i) := by
  obtain ⟨t, rfl, -⟩ := t
  have h1 := C.toDiscCount.toAdd_wordDegree_wordAfter deg t.top t.letter_eq
  have h2 := toAdd_wordDegree_alternatingWord deg (P.arc t.centre) (𝒟₀.chord (P.disc t.centre))
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1 h2)
  change toAdd (wordDegree deg (_ * C.toDiscCount.wordAfter t.top t.letter)) + _ = _
  rw [MonoidHom.map_mul, toAdd_mul, add_assoc, add_comm, add_comm (toAdd _)]
  rfl

end DiscKind.Count

end KnotContact

end

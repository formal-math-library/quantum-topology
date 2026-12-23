/-
The part of a word before the letter of a second positive puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra

/-!
# The last letter of a word

The word of a disc with a second positive puncture stops before the letter of this puncture.  With
`none` for this letter, words are put in front of words so that nothing is kept after it.

## Main definitions

* `KnotContact.readWord`: words put in front of words, up to the letter `none`.

## Main results

* `KnotContact.readWord_alternatingWord`, `KnotContact.readWord_substWord`: the words of discs.
-/

open Monoid.Coprod (inl)

noncomputable section

namespace KnotContact

variable {X Y : Type} {m : ℕ}

/-- The last word that is put in. -/
theorem substWord_snoc (β : Fin (m + 1 + 1) → Multiplicative (ℤ × ℤ)) (v : Fin m → ChordWord X)
    (w : ChordWord X) : substWord β (Fin.snoc v w : Fin (m + 1) → ChordWord X) =
      substWord (fun j => β j.castSucc) v * (w * inl (β (Fin.last (m + 1)))) := by
  rw [substWord, List.ofFn_succ', List.concat_eq_append, List.prod_append, ← mul_assoc]
  simp [substWord]

variable (Y) in
/-- Words are put in front of words, but nothing is kept after the letter `none`. -/
def readWord : ChordWord (Option Y) →* Function.End (ChordWord Y) :=
  Monoid.Coprod.lift
    { toFun g v := inl g * v
      map_one' := funext fun v => by rw [map_one, one_mul]; rfl
      map_mul' g h := funext fun v => by rw [map_mul, mul_assoc]; rfl }
    (FreeMonoid.lift (M := Function.End (ChordWord Y)) fun y v =>
      y.elim 1 fun y => chordLetter y * v)

theorem readWord_inl (g : Multiplicative (ℤ × ℤ)) (v : ChordWord Y) :
    readWord Y (inl g) v = inl g * v :=
  congrArg (fun f : Function.End (ChordWord Y) => f v) (Monoid.Coprod.lift_apply_inl _ _ g)

theorem readWord_chordLetter (y : Option Y) (v : ChordWord Y) :
    readWord Y (chordLetter y) v = y.elim 1 fun y => chordLetter y * v :=
  congrArg (fun f : Function.End (ChordWord Y) => f v)
    ((Monoid.Coprod.lift_apply_inr _ _ _).trans (FreeMonoid.lift_eval_of _ y))

theorem readWord_mul (w w' : ChordWord (Option Y)) (v : ChordWord Y) :
    readWord Y (w * w') v = readWord Y w (readWord Y w' v) := by
  rw [map_mul]
  rfl

/-- Words without the letter `none` are put in front. -/
theorem readWord_substWord_mul (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    {v' : Fin m → ChordWord (Option Y)} {v : Fin m → ChordWord Y}
    (h : ∀ j w, readWord Y (v' j) w = v j * w) (w : ChordWord Y) :
    readWord Y (substWord β v') w = substWord β v * w := by
  induction m generalizing w with
  | zero => simp [substWord, readWord_inl]
  | succ m ih =>
    rw [← Fin.snoc_init_self v', ← Fin.snoc_init_self v, substWord_snoc, substWord_snoc,
      readWord_mul, readWord_mul, readWord_inl, h, mul_assoc, mul_assoc]
    exact ih _ (fun j => h j.castSucc) _

/-- The word of a disc without the letter `none`. -/
theorem readWord_alternatingWord_some (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (e : Fin m → Y)
    (w : ChordWord Y) :
    readWord Y (alternatingWord β fun i => some (e i)) w = alternatingWord β e * w := by
  rw [← substWord_chordLetter, ← substWord_chordLetter]
  exact readWord_substWord_mul β (fun i => readWord_chordLetter _) w

/-- A word with another word put in at its end. -/
theorem readWord_substWord (β : Fin (m + 1 + 1) → Multiplicative (ℤ × ℤ)) (e : Fin m → Y)
    (w : ChordWord (Option Y)) (v : ChordWord Y) :
    readWord Y (substWord β (Fin.snoc (fun i => chordLetter (some (e i))) w :
      Fin (m + 1) → ChordWord (Option Y))) v =
        alternatingWord (fun j => β j.castSucc) e *
          readWord Y w (inl (β (Fin.last (m + 1))) * v) := by
  rw [substWord_snoc, readWord_mul, readWord_mul, readWord_inl]
  exact readWord_substWord_mul _ (fun j => readWord_chordLetter _) _

/-- The word of a disc with a second positive puncture. -/
theorem readWord_alternatingWord (β : Fin (m + 1 + 1) → Multiplicative (ℤ × ℤ)) (e : Fin m → Y)
    (v : ChordWord Y) :
    readWord Y (alternatingWord β
      (Fin.snoc (fun i => some (e i)) none : Fin (m + 1) → Option Y)) v =
        alternatingWord (fun j => β j.castSucc) e := by
  have h := readWord_substWord β e (chordLetter none) v
  rw [readWord_chordLetter, Option.elim_none, mul_one] at h
  rw [← h, ← substWord_chordLetter]
  exact congrArg (fun w => readWord Y (substWord β w) v)
    (Fin.comp_snoc chordLetter (fun i => some (e i)) none)

end KnotContact

import Canon.Lemmas.SharedLemmasB.ArtinWords
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Artin's endomorphisms, letter by letter

Artin's action of a braid generator on a free group is defined in the library as an endomorphism
of the free group of rank `n` (`Braid.artinEndomorphism`) and as a substitution of words for the
letters of a word (`Braid.artinLetterWord`). The word of a letter is the reduced word of its image
under the endomorphism, and for the inverse of the braid generator that of its preimage.

## Main results

* `Published.Links.Braid.artinLetterWord_true`: the word for a braid generator.
* `Published.Links.Braid.artinLetterWord_false_eq_iff`: the word for the inverse of a braid
  generator.
-/

namespace Published.Links.Braid

open FreeGroup

/-- The word that Artin's action of a braid letter puts in place of a letter is reduced. -/
theorem isReduced_artinLetterWord (l x : ℕ × Bool) : IsReduced (Braid.artinLetterWord l x) := by
  obtain ⟨i, e⟩ := l
  obtain ⟨m, b⟩ := x
  unfold Braid.artinLetterWord
  cases e <;> split_ifs <;> simp [FreeGroup.IsReduced]

variable {n : ℕ}

/-- The reduced word of an element of the free group of rank `n` in the free group on the natural
numbers. -/
theorem toWord_map_val (g : FreeGroup (Fin n)) :
    (FreeGroup.map Fin.val g).toWord = g.toWord.map (Prod.map Fin.val id) := by
  conv_lhs => rw [← mk_toWord (x := g), SharedLemmasB.map_val_mk, toWord_mk]
  refine IsReduced.reduce_eq ?_
  refine (List.isChain_map _).2 ((isReduced_toWord (x := g)).imp fun a b h hab => h (Fin.ext hab))

/-- The free group of rank `n` embeds into the free group on the natural numbers. -/
theorem map_val_injective : Function.Injective (FreeGroup.map (Fin.val : Fin n → ℕ)) :=
  fun g h hgh => toWord_injective <|
    List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) <| by
      rw [← toWord_map_val, ← toWord_map_val, hgh]

/-- **`Braid.artinLetterWord` agrees with `Braid.artinEndomorphism`.** The word that the braid
generator `i` puts in place of the letter `x` is the reduced word of the image of `x` under the
endomorphism of `i`. -/
theorem artinLetterWord_true (i : Fin (n - 1)) (x : Fin n × Bool) :
    Braid.artinLetterWord (i, true) (x.1, x.2) =
      (Braid.artinEndomorphism i (FreeGroup.mk [x])).toWord.map (Prod.map Fin.val id) := by
  rw [← toWord_map_val, SharedLemmasB.map_val_artinEndomorphism, SharedLemmasB.map_val_mk]
  exact (isReduced_artinLetterWord _ _).reduce_eq.symm.trans
    (congrArg toWord (Braid.mk_artinLetterWord (i, true) (x.1, x.2)))

/-- **`Braid.artinLetterWord` agrees with the inverse of `Braid.artinEndomorphism`.** The word that
the inverse of the braid generator `i` puts in place of the letter `x` is the reduced word of the
element that the endomorphism of `i` maps to `x`. -/
theorem artinLetterWord_false_eq_iff (i : Fin (n - 1)) (x : Fin n × Bool) (g : FreeGroup (Fin n)) :
    Braid.artinLetterWord (i, false) (x.1, x.2) = g.toWord.map (Prod.map Fin.val id) ↔
      Braid.artinEndomorphism i g = FreeGroup.mk [x] := by
  have h : toWord (Braid.artinLetter (i, false) (FreeGroup.map Fin.val (FreeGroup.mk [x]))) =
      Braid.artinLetterWord (i, false) (x.1, x.2) := by
    rw [SharedLemmasB.map_val_mk]
    exact (congrArg toWord (Braid.mk_artinLetterWord (i, false) (x.1, x.2))).symm.trans
      (isReduced_artinLetterWord _ _).reduce_eq
  rw [← h, ← toWord_map_val, toWord_injective.eq_iff,
    ← map_val_injective.eq_iff (b := FreeGroup.mk [x]), SharedLemmasB.map_val_artinEndomorphism]
  exact ⟨fun e => e ▸ MulAut.apply_inv_self _ _ _, fun e => e ▸ MulAut.inv_apply_self _ _ _⟩

end Published.Links.Braid

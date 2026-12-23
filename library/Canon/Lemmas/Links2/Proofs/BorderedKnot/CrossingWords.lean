import Canon.Lemmas.BorderedKnot.Duality.DD.Tables
import Canon.Lemmas.Braid.Basic

/-!
# Words of crossings

The proof that the bordered invariant of a knot does not change under the moves of crossings checks
these moves on words of crossings in a window of two or three points. These words are words in the
generators of the official braid groups and their inverses, and the two words of a move are the same
braid.

## Main definitions

* `Published2.Links.BorderedKnot.crossing`: the crossing of a letter of a braid word.

## Main results

* `Published2.Links.BorderedKnot.exists_word_cancelWord`: the two opposite crossings are a word for
  the trivial braid.
* `Published2.Links.BorderedKnot.exists_word_braidWord`: the two words of the braid relation.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot.DDWindow _root_.Braid _root_.Braid.BraidGroup

/-- The crossing in a window of a letter of a braid word: `true` marks a generator and `false` the
inverse of one, and the points of a window are numbered from one. -/
def crossing {n : ℕ} (x : Fin (n - 1) × Bool) : Cross := (x.2, x.1 + 1)

/-- Two opposite crossings are a word of the trivial braid on two strands. -/
theorem exists_word_cancelWord (p : Bool) : ∃ l : List (Fin (2 - 1) × Bool),
    l.map crossing = cancelWord p ∧ mk 2 (FreeGroup.mk l) = 1 :=
  ⟨[(0, !p), (0, p)], rfl, (congrArg (mk 2)
    (Quot.sound (FreeGroup.Red.Step.not_rev (L₁ := []) (L₂ := [])))).trans (map_one _)⟩

/-- The two words of three crossings are the two sides of the braid relation between the generators
on three strands. -/
theorem exists_word_braidWord : ∃ l l' : List (Fin (3 - 1) × Bool),
    l.map crossing = braidWord ∧ l'.map crossing = braidWord' ∧
      mk 3 (FreeGroup.mk l) = σ 0 * σ 1 * σ 0 ∧ mk 3 (FreeGroup.mk l') = σ 1 * σ 0 * σ 1 ∧
        mk 3 (FreeGroup.mk l) = mk 3 (FreeGroup.mk l') :=
  ⟨[(0, true), (1, true), (0, true)], [(1, true), (0, true), (1, true)], rfl, rfl, rfl, rfl,
    σ_braid rfl⟩

end Published2.Links.BorderedKnot

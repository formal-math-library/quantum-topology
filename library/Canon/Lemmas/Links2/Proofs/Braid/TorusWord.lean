import Canon.Braid.Torus
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.LMOV.Assembly.Twisting
import Canon.Lemmas.LMOV.Cable.LinkWord

/-!
# The word of a torus braid

`LMOV.Configuration.torusWord m r` is a word of numbered letters.  It is the word of the official
torus braid on `m` strands with `r` twists.

## Main results

* `Published2.Links.TorusWord.exists_natWord_eq`: the word is one of the generators of the braid
  group on `m` strands.
* `Published2.Links.TorusWord.mk_eq_torusBraid`: its braid is the official torus braid.
-/

namespace Published2.Links.TorusWord

open Braid LMOV.Cable LMOV.Configuration

variable {m r : ℕ}

/-- The word runs `r` times through the generators of the braid group on `m` strands, in increasing
order. -/
theorem natWord_flatten_eq (m r : ℕ) :
    natWord (List.replicate r ((List.finRange (m - 1)).map fun i => (i, true))).flatten =
      torusWord m r := by
  rw [natWord, torusWord, List.map_flatten, List.map_replicate, List.map_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The letters of the word are generators of the braid group on `m` strands. -/
theorem exists_natWord_eq (m r : ℕ) :
    ∃ w : List (Fin (m - 1) × Bool), natWord w = torusWord m r :=
  ⟨_, natWord_flatten_eq m r⟩

/-- **The braid of the word is the official torus braid.** -/
theorem mk_eq_torusBraid {w : List (Fin (m - 1) × Bool)} (hw : natWord w = torusWord m r) :
    BraidGroup.mk m (FreeGroup.mk w) = torusBraid m r := by
  have hinj : Function.Injective fun l : Fin (m - 1) × Bool => (l.1.val, l.2) := fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  rw [List.map_injective_iff.2 hinj (hw.trans (natWord_flatten_eq m r).symm),
    ClosedBraid.mk_flatten_replicate, mk_map_true_eq_prod, torusBraid, zpow_natCast]

end Published2.Links.TorusWord

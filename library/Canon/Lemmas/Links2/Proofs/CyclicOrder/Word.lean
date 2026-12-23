/-
The boundary words of a cyclic order of signed letters.
-/
import Canon.Lemmas.Links2.Proofs.CyclicOrder.FaceTurn
import Canon.Published2.FaceWord

/-!
# The boundary words of a cyclic order

The proofs read a word `Canon.CyclicOrder.word` off each boundary circle of a cyclic order of signed
letters. The circle is a face of the ribbon graph of the cyclic order, and the word runs once round
it, backwards and with the letters reversed: it is inverse to the official word of this face.

## Main results

* `Published2.Links.CyclicOrder.word_eq`: the word in terms of the official walk round the face.
* `Published2.Links.CyclicOrder.inv_mk_word`: in the free group the word is inverse to the official
  one.
-/

open Canon.CyclicOrder (Circles start word)

namespace Published2.Links.CyclicOrder

/-- A word is the product of its letters. -/
private theorem mk_eq_prod {α : Type*} (L : List (α × Bool)) :
    FreeGroup.mk L = (L.map fun l => FreeGroup.mk [l]).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [List.map_cons, List.prod_cons, ← ih, FreeGroup.mul_mk, List.singleton_append]

variable {α : Type} [Fintype α] [DecidableEq α] (N : Equiv.Perm (α × Bool)) (c : Circles N)

/-- **The word of a circle** is the official walk `Published2.facialWalk` round the face, read
backwards with the signs of the letters exchanged. -/
theorem word_eq : word N c = FreeGroup.invRev (facialWalk (toRibbonGraph N) (start N c)) :=
  congrArg FreeGroup.invRev (List.range_map_iterate _ _ _)

/-- **The word of a circle is inverse to the official word of the face.** Label the half-edges of
the ribbon graph of a cyclic order by their letters, as elements of the free group. Then the
official `Published2.faceWord` of a face is the inverse of the word of the proofs. -/
theorem inv_mk_word : (FreeGroup.mk (word N c))⁻¹ =
    faceWord (Γ := toRibbonGraph N) (fun l : α × Bool => FreeGroup.mk [l]) (start N c) := by
  rw [FreeGroup.inv_mk, word_eq]
  exact (congrArg FreeGroup.mk FreeGroup.invRev_invRev).trans (mk_eq_prod _)

end Published2.Links.CyclicOrder

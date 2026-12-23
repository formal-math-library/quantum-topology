import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Homfly.LinkingCable

/-!
# The pieces of an encircling strand

`Homfly.encirclingPieces k` lists the pieces of the word by which the last of `k + 2` strands goes
once around the first one.  The braid of this word is the official pure braid
`Braid.PureBraidGroup.A` of the first and the last strand.

## Main results

* `Published2.Links.Homfly.mk_encirclingPieces`: the agreement for every number of strands.
-/

open Braid Braid.PureBraidGroup Homfly

namespace Published2.Links.Homfly

/-- Among `m + 2` strands the pieces by which the strand `k + 1` goes once around the first one give
the pure braid of these two strands. -/
theorem mk_map_encirclingPieces {m : ℕ} : ∀ {k : ℕ} (h : k ≤ m),
    BraidGroup.mk (m + 2) (FreeGroup.mk (((encirclingPieces k).map
        (Option.map (Prod.map (Fin.castLE (Nat.succ_le_succ h)) id))).flatMap linkingPieceWord)) =
      A 0 ⟨k + 1, by omega⟩
  | 0, h => by
    refine Eq.trans ?_ (A_adjacent (n := m + 2) ⟨0, by omega⟩).symm
    rw [pow_two]
    rfl
  | k + 1, h => by
    have hk : k ≤ m := by omega
    have e := A_succ_right (s := (0 : Fin (m + 2))) (t := ⟨k + 1, by omega⟩)
      (by simp [Fin.lt_def]) (by simp; omega)
    have hw : ((encirclingPieces (k + 1)).map
        (Option.map (Prod.map (Fin.castLE (Nat.succ_le_succ h)) id))).flatMap linkingPieceWord =
        [(⟨k + 1, by omega⟩, true)] ++ ((encirclingPieces k).map
          (Option.map (Prod.map (Fin.castLE (Nat.succ_le_succ hk)) id))).flatMap linkingPieceWord ++
            [(⟨k + 1, by omega⟩, false)] := by
      rw [encirclingPieces, List.map_cons, List.map_append, List.map_map, Option.map_comp_map,
        List.flatMap_cons, List.flatMap_append]
      rfl
    rw [hw, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, mk_map_encirclingPieces hk]
    exact e.symm

/-- **The pieces of an encircling strand give the pure braid of the first and the last strand**, in
which these two make one full twist around each other, for every number of strands. -/
theorem mk_encirclingPieces (k : ℕ) :
    BraidGroup.mk (k + 2) (FreeGroup.mk ((encirclingPieces k).flatMap linkingPieceWord)) =
      A 0 (Fin.last (k + 1)) := by
  refine Eq.trans ?_ (mk_map_encirclingPieces le_rfl)
  simp

end Published2.Links.Homfly

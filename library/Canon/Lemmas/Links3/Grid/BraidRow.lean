/-
The crossings in one row of the braid of a grid diagram.
-/
import Canon.Lemmas.Grid.EventHop
import Canon.Published3.Grid.Braid

/-!
# The rows of the braid of a grid diagram

The horizontal arc of a row of a grid diagram crosses some of the vertical arcs that pass through
the row.  These crossings have consecutive positions: from the number of strands on the left of the
one end of the horizontal arc to the number of strands on the left of the other end.

## Main results

* `Published3.Grid.X_symm_notMem_columnsThrough`, `Published3.Grid.O_symm_notMem_columnsThrough`:
  the vertical arcs at the ends of the horizontal arc do not pass through the row.
* `Published3.Grid.filterMap_finRange_eq_filterMap_range'`: the positions of the crossings.
-/

namespace Published3.Grid

open _root_.Grid.Events

variable {n : ℕ}

/-- The vertical arc that ends in a row does not pass through it. -/
theorem X_symm_notMem_columnsThrough (D : Grid.Diagram n) (t : Fin n) :
    D.X.symm t ∉ columnsThrough D t := by
  rw [columnsThrough, Finset.mem_filter, Equiv.apply_symm_apply]
  rintro ⟨-, h | h⟩ <;> omega

/-- The vertical arc that begins in a row does not pass through it. -/
theorem O_symm_notMem_columnsThrough (D : Grid.Diagram n) (t : Fin n) :
    D.O.symm t ∉ columnsThrough D t := by
  rw [columnsThrough, Finset.mem_filter, Equiv.apply_symm_apply]
  rintro ⟨-, h | h⟩ <;> omega

/-- The letter of a crossing consists of the position of the vertical arc among those that pass
through the row and of the direction of the horizontal arc. -/
theorem map_crossing (D : Grid.Diagram n) (t c : Fin n) :
    (crossing D t c).map (fun a => (a.1.val, a.2)) =
      if c ∈ columnsThrough D t ∧
          (D.X.symm t < c ∧ c < D.O.symm t ∨ D.O.symm t < c ∧ c < D.X.symm t) then
        some (rank (columnsThrough D t) c, decide (D.O.symm t < D.X.symm t))
      else none := by
  unfold crossing
  split_ifs <;> rfl

/-- The elements of a set `S` between `a` and `b`, listed upwards, have consecutive positions in
`S`. -/
theorem map_rank_filter_finRange {S : Finset (Fin n)} {a b : Fin n} (ha : a ∉ S) :
    ((List.finRange n).filter fun c => c ∈ S ∧ a < c ∧ c < b).map (rank S) =
      List.range' (rank S a) (rank S b - rank S a) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (List.pairwise_lt_range' (step := 1))
    fun k => ?_
  · refine List.pairwise_map.2 (List.pairwise_filter.2 ((List.pairwise_lt_finRange n).imp ?_))
    intro c c' h hc _
    exact rank_lt_rank (of_decide_eq_true hc).1 h
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_range'_1]
    constructor
    · rintro ⟨c, ⟨hc, hac, hcb⟩, rfl⟩
      have h1 := (lt_iff_rank_le ha hc).1 hac
      have h2 := rank_lt_rank hc hcb
      omega
    · intro hk
      have hb : rank S b ≤ S.card := Finset.card_filter_le _ _
      obtain ⟨c, hc, rfl⟩ := exists_rank_eq S (p := k) (by omega)
      exact ⟨c, ⟨hc, (lt_iff_rank_le ha hc).2 hk.1, (rank_lt_rank_iff hc).1 (by omega)⟩, rfl⟩

/-- A letter for each of the elements of `S` between `a` and `b`, which depends on its position in
`S` alone, as a letter for each of the consecutive positions. -/
theorem filterMap_finRange_eq_filterMap_range' {β : Type*} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∉ S) (g : ℕ → Option β) (f : Fin n → Option β)
    (hf : ∀ c, f c = if c ∈ S ∧ a < c ∧ c < b then g (rank S c) else none) :
    (List.finRange n).filterMap f =
      (List.range' (rank S a) (rank S b - rank S a)).filterMap g := by
  rw [← map_rank_filter_finRange ha, List.filterMap_map, List.filterMap_filter]
  refine List.filterMap_congr fun c _ => ?_
  rw [hf]
  simp

end Published3.Grid

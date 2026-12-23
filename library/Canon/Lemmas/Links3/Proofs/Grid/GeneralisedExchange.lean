import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.GeneralisedExchange
import Canon.Published3.Grid.GeneralisedExchange

/-!
# The hypothesis of a generalised exchange move

The proof of the bound on Reidemeister moves exchanges two neighbouring blocks of columns of a grid
diagram when a condition on the rows below a level and another one on the rows from there on hold.
This is the official condition for the band of rows that begins at the bottom of the diagram.

## Main results

* `Published3.Links.GeneralisedExchange.isExchangeable_iff`: the two conditions agree.
-/

open LowDimensionalTopology

namespace Published3.Links.GeneralisedExchange

/-- **Blocks that may change places**: the hypothesis in the proof is the official one for the band
of the rows below the level. -/
theorem isExchangeable_iff {n : ℕ} (G : Grid.Diagram n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (t : ℕ) : GridMoves.IsExchangeable G a b c t ↔ Published3.Grid.IsExchangeable G a b c 0 t := by
  rw [Published3.Grid.IsExchangeable, and_iff_right hab, and_iff_right hbc]
  refine forall_congr' fun r => ?_
  by_cases hr : r.val < t
  · rw [if_pos (Or.inl ⟨r.val.zero_le, hr⟩)]
    exact ⟨fun h => h.1 hr, fun h => ⟨fun _ => h, fun h' => absurd hr h'.not_gt⟩⟩
  · rw [if_neg fun h => h.elim (fun h' => hr h'.2) fun h' => t.not_lt_zero h'.1]
    exact ⟨fun h => h.2 (not_lt.1 hr), fun h => ⟨fun h' => absurd h' hr, fun _ => h⟩⟩

end Published3.Links.GeneralisedExchange

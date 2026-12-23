/-
The operators of a stabilization: no return to the new lattice point after a round.
-/
import Canon.Lemmas.Grid.PointReturn
import Canon.Lemmas.Grid.StabilizationDefs
import Canon.Lemmas.Grid.StabilizationKinds

/-!
# No return to the new lattice point after a round

Let `G'` be a stabilization next to an `X`, with the new column `p` and the block of four cells
around the new lattice point `(c.succ, j.succ)`; the other column of the block is
`p.succAbove c`.  The operators `Grid.Diagram.stabOp` count the empty rectangles of `G'` by
their multiplicities at the cell of the `O` of `p`, the cell of the `X` of `p`, the cell of the
`X` of the other column and the fourth, empty, cell of the block.

A rectangle that contains exactly one of the four cells has the lattice point as a corner, and a
rectangle that contains exactly two of them, in one row or in one column, has the point inside a
side.  For each of the two patterns of the block, and for both positions of the new column, the
composite of the operators for a rectangle leaving the point, for at least one round of two
rectangles with the point inside a vertical side, for a rectangle with the point inside a
horizontal side and for a rectangle returning to the point is zero
(`Grid.Diagram.stabOp_return_of_blockOne`, `Grid.Diagram.stabOp_return_of_blockTwo`): these are
`Grid.Diagram.weightedChainOp_return_eq_zero` and its form turned by a half-turn.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} {G' : Diagram (n + 1)} {k : Type*} [CommRing k] {S : EmptyRectB (n + 1) → ℤˣ}
  {p : Fin (n + 1)} {c j : Fin n}

/-- **No return after a round, first pattern.**  In the first pattern of the block, the
composite of the operators counting the rectangles that contain, of the four cells, only the
empty one, then at least once the two cells of the column `p` followed by the two cells of the
other column, then the two cells of the row of the `O` of `p`, then only the cell of the `X` of
`p`, is zero. -/
theorem stabOp_return_of_blockOne (hB : G'.BlockOne p c j) (t : ℕ) :
    G'.stabOp k S p (p.succAbove c) (0, 1, 0, 0) ∘ₗ G'.stabOp k S p (p.succAbove c) (1, 0, 1, 0) ∘ₗ
      ((G'.stabOp k S p (p.succAbove c) (0, 0, 1, 1) ∘ₗ
        G'.stabOp k S p (p.succAbove c) (1, 1, 0, 0)) ^ (t + 1)) ∘ₗ
          G'.stabOp k S p (p.succAbove c) (0, 0, 0, 1) = 0 := by
  have hu : ((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) := by simp
  have hg : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
  obtain ⟨hX₁, hX₂, ⟨rfl, hO⟩ | ⟨rfl, hO⟩⟩ := hB
  · rw [Fin.succAbove_succ_self]
    unfold stabOp kindOf
    rw [hO, hX₂]
    simp only [Prod.mk.injEq]
    refine G'.weightedChainOp_return_eq_zero (β := c.succ) (α := j.succ) ?_ ?_ ?_ ?_ ?_ t
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_sw_iff hu hg).1 ⟨h3, h1, h4, h2⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_east_iff hu hg).1 ⟨h3, h1, h4, h2⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_west_iff hu hg).1 ⟨h3, h1, h4, h2⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_north_iff hu hg).1 ⟨h3, h1, h4, h2⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_se_iff hu hg).1 ⟨h3, h1, h4, h2⟩
  · rw [Fin.succAbove_castSucc_self]
    unfold stabOp kindOf
    rw [hO, hX₁]
    simp only [Prod.mk.injEq]
    refine G'.weightedChainOp_return_eq_zero' (β := c.succ) (α := j.succ) ?_ ?_ ?_ ?_ ?_ t
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_ne_iff hu hg).1 ⟨h2, h4, h1, h3⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_west_iff hu hg).1 ⟨h2, h4, h1, h3⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_east_iff hu hg).1 ⟨h2, h4, h1, h3⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_south_iff hu hg).1 ⟨h2, h4, h1, h3⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_nw_iff hu hg).1 ⟨h2, h4, h1, h3⟩

/-- **No return after a round, second pattern.**  In the second pattern of the block, the
composite of the operators counting the rectangles that contain, of the four cells, only the
cell of the `X` of `p`, then at least once the two cells of the other column followed by the two
cells of the column `p`, then the two cells of the row of the `O` of `p`, then only the empty
cell, is zero. -/
theorem stabOp_return_of_blockTwo (hB : G'.BlockTwo p c j) (t : ℕ) :
    G'.stabOp k S p (p.succAbove c) (0, 0, 0, 1) ∘ₗ G'.stabOp k S p (p.succAbove c) (1, 0, 1, 0) ∘ₗ
      ((G'.stabOp k S p (p.succAbove c) (1, 1, 0, 0) ∘ₗ
        G'.stabOp k S p (p.succAbove c) (0, 0, 1, 1)) ^ (t + 1)) ∘ₗ
          G'.stabOp k S p (p.succAbove c) (0, 1, 0, 0) = 0 := by
  have hu : ((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) := by simp
  have hg : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
  obtain ⟨hX₁, hX₂, ⟨rfl, hO⟩ | ⟨rfl, hO⟩⟩ := hB
  · rw [Fin.succAbove_castSucc_self]
    unfold stabOp kindOf
    rw [hO, hX₁]
    simp only [Prod.mk.injEq]
    refine G'.weightedChainOp_return_eq_zero (β := c.succ) (α := j.succ) ?_ ?_ ?_ ?_ ?_ t
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_sw_iff hu hg).1 ⟨h1, h3, h2, h4⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_east_iff hu hg).1 ⟨h1, h3, h2, h4⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_west_iff hu hg).1 ⟨h1, h3, h2, h4⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_north_iff hu hg).1 ⟨h1, h3, h2, h4⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_se_iff hu hg).1 ⟨h1, h3, h2, h4⟩
  · rw [Fin.succAbove_succ_self]
    unfold stabOp kindOf
    rw [hO, hX₂]
    simp only [Prod.mk.injEq]
    refine G'.weightedChainOp_return_eq_zero' (β := c.succ) (α := j.succ) ?_ ?_ ?_ ?_ ?_ t
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_ne_iff hu hg).1 ⟨h4, h2, h3, h1⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_west_iff hu hg).1 ⟨h4, h2, h3, h1⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_east_iff hu hg).1 ⟨h4, h2, h3, h1⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_south_iff hu hg).1 ⟨h4, h2, h3, h1⟩
    · rintro r ⟨h1, h2, h3, h4⟩
      exact (r.chain_nw_iff hu hg).1 ⟨h4, h2, h3, h1⟩

end Diagram

end Grid

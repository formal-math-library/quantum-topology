/-
The two winding numbers around the squares of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join
import Canon.Published3.Grid.WindingNumber

/-!
# Winding numbers from the rows of a grid diagram

The exterior of a grid diagram carries an integer on every square of the grid: the algebraic number
of times that the rows up to the square pass over its gap of columns.  It is the opposite of the
winding number of the link of the diagram around the upper right corner of the square, which is the
sum of the official winding numbers `Published3.Grid.windingNumber` of its components.

## Main results

* `Published2.Links.SquareWinding.squareWinding_eq`.
-/

namespace Published2.Links.SquareWinding

open Finset LowDimensionalTopology.GridJoin Published3.Grid

variable {n : ℕ} (G : Grid.Diagram n)

/-- The winding number of the whole link counts the decorations below the point and to its left. -/
theorem sum_windingNumber (i j : ℕ) : ∑ c, windingNumber G c i j =
    ∑ k : Fin n with k.val < i,
      ((if (G.O k : ℕ) < j then 1 else 0) - if (G.X k : ℕ) < j then 1 else 0) := by
  rw [sum_filter, ← sum_fiberwise _ G.comp]
  refine sum_congr rfl fun c _ => ?_
  rw [windingNumber, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> omega

/-- The winding number of the whole link, from the crossings of the rows with the ray from the point
downwards: a row counts `1` if the link runs to the right there, from an `O` on the left of the ray
to an `X` on its right, and `-1` if it runs to the left. -/
theorem sum_windingNumber_eq_rows (i j : ℕ) : ∑ c, windingNumber G c i j =
    ∑ r : Fin n with r.val < j, ((if (G.O.symm r : ℕ) < i ∧ i ≤ G.X.symm r then 1 else 0) -
      if (G.X.symm r : ℕ) < i ∧ i ≤ G.O.symm r then 1 else 0) := by
  have h (σ : Equiv.Perm (Fin n)) :
      ∑ k : Fin n with k.val < i, (if (σ k : ℕ) < j then (1 : ℤ) else 0) =
        ∑ r : Fin n with r.val < j, if (σ.symm r : ℕ) < i then (1 : ℤ) else 0 := by
    rw [sum_filter, sum_filter]
    refine sum_equiv σ (by simp) fun k _ => ?_
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> rfl
  rw [sum_windingNumber, sum_sub_distrib, h, h, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> omega

/-- The number that the rows up to `k` give to the gap after the column `g` is the opposite of the
winding number of the link around the corner `(g + 1, k + 1)`, for every grid diagram and every
square: the one follows the rows from `X` to `O`, the other from `O` to `X`. -/
theorem squareWinding_eq (g k : Fin n) :
    squareWinding G g k = -∑ c, windingNumber G c (g + 1) (k + 1) := by
  rw [squareWinding, sum_windingNumber_eq_rows, ← sum_neg_distrib]
  refine sum_congr ?_ fun r _ => ?_
  · ext r
    simp
  · simp only [rowCross]
    split_ifs <;> omega

end Published2.Links.SquareWinding

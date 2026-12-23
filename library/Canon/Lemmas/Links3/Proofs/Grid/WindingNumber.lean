import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.AlexanderCount
import Canon.Published3.Grid.WindingNumber

/-!
# Weights of grid states and winding numbers

The count of the generators of a grid complex in one Alexander grading gives a weight to every
lattice point of the diagram. Less the number of the columns to the left of the point, it is the
winding number of the link about the point, the sum of the official winding numbers of its
components (`Published3.Grid.windingNumber`); for a knot this is a single one.

## Main results

* `Published3.Links.GridWindingNumber.weight_eq`: the weight of a lattice point.
* `Published3.Links.GridWindingNumber.stateWeight_eq`: the weight of a grid state.
-/

namespace Published3.Links.GridWindingNumber

open Finset FurtherProofs.RationalSurgery.Grid

variable {n : ℕ} (G : _root_.Grid.Diagram n)

/-- The weight of a lattice point as a sum over the columns to its left. -/
theorem weight_eq_sum (i j : Fin n) : (Diagram.weight G i j : ℤ) =
    ∑ k, if k < i then (if j ≤ G.X k then (1 : ℤ) else 0) - (if j ≤ G.O k then 1 else 0) + 1
      else 0 := by
  rw [Diagram.weight, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Fin.lt_def, Fin.le_def]
  push_cast
  split_ifs <;> omega

/-- **The weight of a lattice point** is the number of the columns to its left plus the winding
numbers of the components about it. -/
theorem weight_eq (i j : Fin n) :
    (Diagram.weight G i j : ℤ) = i + ∑ c, Grid.windingNumber G c i j := by
  have h : ∀ c, Grid.windingNumber G c i j = ∑ k with G.comp k = c,
      if k < i then (if j ≤ G.X k then (1 : ℤ) else 0) - (if j ≤ G.O k then 1 else 0) else 0 := by
    intro c
    rw [Grid.windingNumber, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fin.lt_def, Fin.le_def]
    split_ifs <;> omega
  have hi : (i : ℤ) = ∑ k, if k < i then 1 else 0 := by
    rw [sum_boole, show univ.filter (fun k => k < i) = Iio i by ext; simp, Fin.card_Iio]
  rw [sum_congr rfl fun c _ => h c, sum_fiberwise, hi, weight_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> omega

/-- **The weight of a grid state** is the sum of its winding numbers for all components plus a
number that depends only on the size of the diagram. -/
theorem stateWeight_eq (x : _root_.Grid.State n) :
    (Diagram.stateWeight G x : ℤ) = n.choose 2 + ∑ c, Grid.stateWinding G c x := by
  have h : ∑ i : Fin n, ((i : ℕ) : ℤ) = n.choose 2 := by
    rw [Nat.choose_two_right, ← sum_range_id, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  simp only [Diagram.stateWeight, Nat.cast_sum, weight_eq, sum_add_distrib, h, Grid.stateWinding]
  rw [sum_comm]

end Published3.Links.GridWindingNumber

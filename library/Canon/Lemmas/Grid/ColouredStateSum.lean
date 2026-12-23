/-
The multi-graded state sum of a grid diagram as a determinant.
-/
import Canon.Lemmas.Grid.ColouredJumpMatrix
import Canon.Lemmas.Grid.StateSumDet

/-!
# The multi-graded state sum of a grid diagram as a determinant

The state sum of a grid diagram of a link is the sum over the grid states `x` of
`(-1) ^ M(x) t ^ A(x)`, where `M` is the Maslov function and `A` the Alexander function with
one coordinate for every component.  For the component `c` the number `A_c(x)` is a constant
minus the number of the rows of `c` that are met, among the strands of the braid of the diagram,
below the points of `x` (`Grid.Diagram.alexander_add_sum_compRankBefore`).  So the state sum is,
up to a sign and a monomial, the determinant of the matrix of the weights of all points of the
grid (`Grid.Diagram.colouredWeight`), every row being coloured by the inverse of the variable of
its component (`Grid.Diagram.sum_single_alexander_eq_det`).

## Main definitions

* `Grid.Diagram.compRankBefore G c i j`: the number of rows of the component `c` met before the
  column `i` below the row `j`.
* `Grid.Diagram.rowColour G j`: the inverse of the variable of the component of the row `j`, a
  unit of the group ring of `ℚ ^ G.Component`.
-/

open Finset Equiv AddMonoidAlgebra

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The number of rows below the row `j` that lie on the component `c` and are met before the
column `i`. -/
def compRankBefore (G : Diagram n) (c : G.Component) (i : ℕ) (j : Fin n) : ℕ :=
  ((G.rowsBefore i).filter fun r => r < j ∧ G.comp (G.O.symm r) = c).card

/-- The number of rows of a component met below a row as a sum of indicators: the rows below
`j` with their `O` in a column of `c` on the left of the column `i`, minus those with their `X`
in such a column, plus the rows of `c` whose `X` lies on the left of their `O`. -/
theorem compRankBefore_cast (G : Diagram n) (c : G.Component) (i : ℕ) (j : Fin n) :
    (G.compRankBefore c i j : ℤ) =
      (∑ a ∈ G.columns c, if G.O a < j ∧ (a : ℕ) < i then (1 : ℤ) else 0) -
        (∑ b ∈ G.columns c, if G.X b < j ∧ (b : ℕ) < i then (1 : ℤ) else 0) +
        ∑ r : Fin n,
          if r < j ∧ G.X.symm r < G.O.symm r ∧ G.comp (G.O.symm r) = c then (1 : ℤ) else 0 := by
  have hO := Equiv.sum_comp G.O (fun r : Fin n => if G.comp (G.O.symm r) = c then
    (if r < j ∧ ((G.O.symm r : Fin n) : ℕ) < i then (1 : ℤ) else 0) else 0)
  have hX := Equiv.sum_comp G.X (fun r : Fin n => if G.comp (G.X.symm r) = c then
    (if r < j ∧ ((G.X.symm r : Fin n) : ℕ) < i then (1 : ℤ) else 0) else 0)
  simp only [Equiv.symm_apply_apply] at hO hX
  unfold columns
  rw [Finset.sum_filter, Finset.sum_filter, hO, hX, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  unfold compRankBefore rowsBefore
  rw [Finset.card_filter, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  have hne : ((G.O.symm r : Fin n) : ℕ) ≠ G.X.symm r := fun h =>
    G.symm_O_ne_symm_X r (Fin.ext h)
  have hc := G.comp_X_symm r
  simp only [Fin.lt_def, hc]
  by_cases hcc : G.comp (G.O.symm r) = c
  · simp only [hcc, and_true, if_true]
    split_ifs <;> omega
  · simp only [hcc, and_false, if_false, ite_self, sub_self, add_zero]

/-- `2J(x, X_c) - 2J(x, O_c)` plus twice the number of the rows of the component `c` met below
the points of the grid state `x` does not depend on `x`. -/
theorem symPairCount_sub_add_compRankBefore (G : Diagram n) (c : G.Component)
    (x y : Perm (Fin n)) :
    symPairCount (statePointsB x) (markPoints G.X (G.columns c)) -
        symPairCount (statePointsB x) (markPoints G.O (G.columns c)) +
        2 * ∑ i : Fin n, (G.compRankBefore c i (x i) : ℤ) =
      symPairCount (statePointsB y) (markPoints G.X (G.columns c)) -
        symPairCount (statePointsB y) (markPoints G.O (G.columns c)) +
        2 * ∑ i : Fin n, (G.compRankBefore c i (y i) : ℤ) := by
  -- the contribution of a row
  set β : Fin n → ℤ := fun r =>
    (∑ j ∈ G.columns c, if r ≤ G.X j then (1 : ℤ) else 0) -
      (∑ j ∈ G.columns c, if r ≤ G.O j then (1 : ℤ) else 0) +
      2 * (G.compRankBefore c 0 r : ℤ) with hβ
  have key : ∀ z : Perm (Fin n),
      symPairCount (statePointsB z) (markPoints G.X (G.columns c)) -
        symPairCount (statePointsB z) (markPoints G.O (G.columns c)) +
        2 * ∑ i : Fin n, (G.compRankBefore c i (z i) : ℤ) = ∑ r, β r := by
    intro z
    rw [← Equiv.sum_comp z β]
    unfold symPairCount
    rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints,
      pairCount_markPoints_statePoints, pairCount_markPoints_statePoints,
      Finset.sum_comm (s := G.columns c), Finset.sum_comm (s := G.columns c), Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : ∑ j ∈ G.columns c,
        ((if i ≤ j ∧ z i ≤ G.X j then (1 : ℤ) else 0) + (if j < i ∧ G.X j < z i then 1 else 0) -
          ((if i ≤ j ∧ z i ≤ G.O j then 1 else 0) + (if j < i ∧ G.O j < z i then 1 else 0)) +
          2 * ((if G.O j < z i ∧ (j : ℕ) < (i : ℕ) then 1 else 0) -
            (if G.X j < z i ∧ (j : ℕ) < (i : ℕ) then 1 else 0)) -
          ((if z i ≤ G.X j then 1 else 0) - (if z i ≤ G.O j then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Fin.lt_def, Fin.le_def]
      split_ifs <;> omega
    have h1 := G.compRankBefore_cast c i (z i)
    have h2 := G.compRankBefore_cast c 0 (z i)
    simp only [Nat.not_lt_zero, and_false, if_false, Finset.sum_const_zero, sub_zero,
      zero_add] at h2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    rw [hβ]
    simp only
    rw [h1, h2]
    linarith
  rw [key x, key y]

/-- **The Alexander function of a component from the positions of the points.**  The Alexander
function of the component `c` at a grid state, plus the number of the rows of `c` met below the
points of the state, does not depend on the state. -/
theorem alexander_add_sum_compRankBefore (G : Diagram n) (c : G.Component)
    (x y : Perm (Fin n)) :
    G.alexander x c + ∑ i : Fin n, (G.compRankBefore c i (x i) : ℚ) =
      G.alexander y c + ∑ i : Fin n, (G.compRankBefore c i (y i) : ℚ) := by
  have h := congrArg (fun m : ℤ => (m : ℚ)) (G.symPairCount_sub_add_compRankBefore c x y)
  push_cast at h
  unfold alexander
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  push_cast
  linarith

/-- The colour of the row `j` in the state sum: the inverse of the variable of the component of
the row, as a unit of the group ring of `ℚ ^ G.Component`. -/
noncomputable def rowColour (G : Diagram n) (j : Fin n) :
    (AddMonoidAlgebra ℤ (G.Component → ℚ))ˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (G.Component → ℚ))
    (toUnits (Multiplicative.ofAdd (-(Pi.single (G.comp (G.O.symm j)) (1 : ℚ)))))

/-- The colour of a row is the monomial with exponent `-1` at the component of the row. -/
theorem rowColour_val (G : Diagram n) (j : Fin n) :
    (G.rowColour j : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      single (-(Pi.single (G.comp (G.O.symm j)) (1 : ℚ))) 1 := rfl

/-- The rows of the `X` and of the `O` of a column have the same colour. -/
theorem rowColour_X (G : Diagram n) (i : Fin n) : G.rowColour (G.X i) = G.rowColour (G.O i) := by
  have h := G.comp_X_symm (G.X i)
  rw [Equiv.symm_apply_apply] at h
  unfold rowColour
  rw [← h, Equiv.symm_apply_apply]

/-- For the colours of the state sum, the weight of a point is the monomial whose exponent at a
component is minus the number of the rows of that component met below the point. -/
theorem colouredWeight_rowColour (G : Diagram n) (i : ℕ) (j : Fin n) :
    (G.colouredWeight G.rowColour i j : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      single (fun c => -(G.compRankBefore c i j : ℚ)) 1 := by
  have h : ∀ r : Fin n, (G.rowColour r : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      AddMonoidAlgebra.of ℤ (G.Component → ℚ)
        (Multiplicative.ofAdd (-(Pi.single (G.comp (G.O.symm r)) (1 : ℚ)))) := fun r => rfl
  rw [colouredWeight_val, Finset.prod_congr rfl fun r _ => h r, ← map_prod, ← ofAdd_sum,
    AddMonoidAlgebra.of_apply, toAdd_ofAdd]
  congr 1
  funext c
  rw [Finset.sum_apply, compRankBefore, ← Finset.filter_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.neg_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **The multi-graded state sum as a determinant.**  The state sum of a grid diagram, the sum
over the grid states `x` of `(-1) ^ M(x) t ^ A(x)`, is `(-1) ^ (n + 1) sign(O)` times a monomial
times the determinant of the matrix of the weights of all points of the grid, every row being
coloured by the inverse of the variable of its component. -/
theorem sum_single_alexander_eq_det (G : Diagram n) :
    ∃ K : G.Component → ℚ,
      ∑ x : Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ) =
        ((-1) ^ (n + 1) * ((Perm.sign G.O : ℤˣ) : ℤ)) • (single K (1 : ℤ) *
          (Matrix.of fun i j : Fin n =>
            (G.colouredWeight G.rowColour i j : AddMonoidAlgebra ℤ (G.Component → ℚ))).det) := by
  refine ⟨fun c => G.alexander 1 c +
    ∑ i : Fin n, (G.compRankBefore c i ((1 : Perm (Fin n)) i) : ℚ), ?_⟩
  set K : G.Component → ℚ := fun c => G.alexander 1 c +
    ∑ i : Fin n, (G.compRankBefore c i ((1 : Perm (Fin n)) i) : ℚ) with hK
  have hterm : ∀ x : Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ) =
      ((-1) ^ (n + 1) * ((Perm.sign G.O : ℤˣ) : ℤ)) • (single K (1 : ℤ) *
        (((Perm.sign x : ℤˣ) : ℤ) • ∏ i : Fin n,
          (G.colouredWeight G.rowColour i (x i) : AddMonoidAlgebra ℤ (G.Component → ℚ)))) := by
    intro x
    have h1 : ∏ i : Fin n,
        (G.colouredWeight G.rowColour i (x i) : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
        single (fun c => -∑ i : Fin n, (G.compRankBefore c i (x i) : ℚ)) 1 := by
      rw [Finset.prod_congr rfl fun (i : Fin n) _ => G.colouredWeight_rowColour (i : ℕ) (x i)]
      have h : ∀ i : Fin n, (single (fun c => -(G.compRankBefore c i (x i) : ℚ)) (1 : ℤ) :
          AddMonoidAlgebra ℤ (G.Component → ℚ)) = AddMonoidAlgebra.of ℤ (G.Component → ℚ)
            (Multiplicative.ofAdd fun c => -(G.compRankBefore c i (x i) : ℚ)) := fun i => rfl
      rw [Finset.prod_congr rfl fun i _ => h i, ← map_prod, ← ofAdd_sum,
        AddMonoidAlgebra.of_apply, toAdd_ofAdd]
      congr 1
      funext c
      rw [Finset.sum_apply, Finset.sum_neg_distrib]
    have h2 : G.alexander x = K + fun c => -∑ i : Fin n, (G.compRankBefore c i (x i) : ℚ) := by
      funext c
      have h := G.alexander_add_sum_compRankBefore c x 1
      rw [Pi.add_apply, hK]
      linarith
    rw [h1, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul, ← h2, smul_smul,
      G.negOnePow_maslov x, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    congr 1
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.smul_sum, ← Finset.mul_sum]
  congr 2
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Units.smul_def]
  rfl

end Diagram

end Grid

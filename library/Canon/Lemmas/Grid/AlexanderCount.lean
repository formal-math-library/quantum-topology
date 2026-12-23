/-
The number of generators of the grid complex of a knot in one Alexander grading is odd.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.AlexanderIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Counting the generators of the grid complex of a knot in one Alexander grading

Let `G` be a grid diagram of a knot, of grid number `n`.  Its Alexander function is, up to a
constant, minus a sum of weights of the points of the grid state:
`A(x) = c - ∑ i, w(i, x i)`, where `w(i, j)` counts the columns `i' < i` whose `X` lies in a row
`≥ j` or whose `O` lies in a row `< j` (`Grid.Diagram.alexander_add_stateWeight`).  From one
vertical circle to the next the weight grows by `0`, `1` or `2`, and by `1` exactly at the
horizontal circles that do not meet the vertical segment of the link between the two.

Over the field with two elements the generating polynomial `∑ x, t ^ w(x)` of the weights of the
grid states is therefore a determinant, that of the matrix `t ^ w(i, j)`
(`Grid.Diagram.det_weightMatrix`).  Subtracting from every row `t` times the row above it shows
that it is `(1 + t) ^ (n - 1) * g` (`Grid.Diagram.det_weightMatrix_eq`), where `g(1)` is the
determinant of the matrix whose first row is constant `1` and whose other rows are the indicator
functions of the vertical segments of the columns `0, …, n - 2`
(`Grid.Diagram.eval_det_reducedMatrix`).  For a knot that matrix is invertible, because the
link passes through all the rows (`Grid.Diagram.det_segmentMatrix`).

Multiplying by the `n`-th power of `1 + t + ⋯ + t ^ T`, which counts the exponent vectors, gives
the result: for all `a` below some bound, the number of the generators `U^m x` of Alexander
grading `a` is odd (`Grid.Diagram.exists_forall_odd_card_generatorDegree`).

## Main results

* `Grid.Diagram.alexander_add_stateWeight`: the Alexander function plus the weight is constant.
* `Grid.Diagram.det_weightMatrix_eq`, `Grid.Diagram.det_segmentMatrix`: the determinant.
* `Grid.Diagram.exists_forall_odd_card_generatorsOfWeight`,
  `Grid.Diagram.exists_forall_odd_card_generatorDegree`: the number of generators of one
  Alexander grading is odd.
-/

namespace Grid

open Equiv Finset Polynomial

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The weight `w(i, j)` of the point in which the vertical circle `i` meets the horizontal
circle `j`: the number of the columns `i' < i` whose `X` lies in a row `≥ j`, plus the number of
the columns `i' < i` whose `O` lies in a row `< j`. -/
def weight (i j : Fin n) : ℕ :=
  ∑ i' : Fin n, ((if i' < i ∧ j ≤ G.X i' then 1 else 0) + (if i' < i ∧ G.O i' < j then 1 else 0))

/-- The weight of a grid state: the sum of the weights of its points. -/
def stateWeight (x : Perm (Fin n)) : ℕ := ∑ i, G.weight i (x i)

/-- `I(x, X) - I(x, O)` plus the weight of the grid state `x` does not depend on `x`: it is
`0 + 1 + ⋯ + (n - 1)`. -/
theorem pairCount_sub_pairCount_add_stateWeight (x : Perm (Fin n)) :
    (pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
      pairCount (statePointsB x) (markPoints G.O univ) + G.stateWeight x =
      ∑ i : Fin n, (i : ℤ) := by
  rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints]
  unfold stateWeight weight
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have h : ∀ j : Fin n, ((if i ≤ j ∧ x i ≤ G.X j then (1 : ℤ) else 0) -
      (if i ≤ j ∧ x i ≤ G.O j then 1 else 0)) +
      ((if j < i ∧ x i ≤ G.X j then 1 else 0) + (if j < i ∧ G.O j < x i then 1 else 0)) =
      (if x i ≤ G.X j then 1 else 0) - (if x i ≤ G.O j then 1 else 0) +
        (if j < i then 1 else 0) := by
    intro j
    by_cases h1 : i ≤ j <;> by_cases h2 : x i ≤ G.X j <;> by_cases h3 : x i ≤ G.O j <;>
      simp [h1, h2, h3, not_lt.mpr, not_le.mp]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hX : ∑ j : Fin n, (if x i ≤ G.X j then (1 : ℤ) else 0) =
      ∑ r : Fin n, (if x i ≤ r then (1 : ℤ) else 0) :=
    Equiv.sum_comp G.X fun r => if x i ≤ r then (1 : ℤ) else 0
  have hO : ∑ j : Fin n, (if x i ≤ G.O j then (1 : ℤ) else 0) =
      ∑ r : Fin n, (if x i ≤ r then (1 : ℤ) else 0) :=
    Equiv.sum_comp G.O fun r => if x i ≤ r then (1 : ℤ) else 0
  rw [hX, hO, sub_self, zero_add, Finset.sum_boole]
  have hc : (univ.filter fun j : Fin n => j < i) = Finset.Iio i := by
    ext j
    simp
  rw [hc, Fin.card_Iio]

/-- For a grid diagram of a knot, the sum of the Alexander function and the weight is the same
for all grid states. -/
theorem alexander_add_stateWeight (hG : ∀ i j, G.comp i = G.comp j) (x y : Perm (Fin n))
    (c : G.Component) :
    G.alexander x c + G.stateWeight x = G.alexander y c + G.stateWeight y := by
  obtain ⟨i₀, rfl⟩ := G.comp_surjective c
  have hcol : G.columns (G.comp i₀) = univ := by
    ext j
    simp [G.mem_columns, hG j i₀]
  have hx := G.pairCount_sub_pairCount_add_stateWeight x
  have hy := G.pairCount_sub_pairCount_add_stateWeight y
  have hx' := congrArg (fun m : ℤ => (m : ℚ)) hx
  have hy' := congrArg (fun m : ℤ => (m : ℚ)) hy
  push_cast at hx' hy'
  unfold alexander
  rw [hcol]
  unfold symPairCount
  rw [pairCount_markPoints_univ_statePoints x G.X, pairCount_markPoints_univ_statePoints x G.O,
    pairCount_markPoints_univ_statePoints y G.X, pairCount_markPoints_univ_statePoints y G.O,
    Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  push_cast
  linarith

/-- The weight vanishes on the first vertical circle. -/
theorem weight_zero (G : Diagram (n + 1)) (j : Fin (n + 1)) : G.weight 0 j = 0 := by
  unfold weight
  simp

/-- From one vertical circle to the next the weight grows by the number of the two conditions
`j ≤ X i`, `O i < j` that hold. -/
theorem weight_succ (G : Diagram (n + 1)) (i : Fin n) (j : Fin (n + 1)) :
    G.weight i.succ j = G.weight i.castSucc j +
      ((if j ≤ G.X i.castSucc then 1 else 0) + (if G.O i.castSucc < j then 1 else 0)) := by
  unfold weight
  have h : ∀ i' : Fin (n + 1),
      ((if i' < i.succ ∧ j ≤ G.X i' then 1 else 0) +
        (if i' < i.succ ∧ G.O i' < j then 1 else 0) : ℕ) =
      ((if i' < i.castSucc ∧ j ≤ G.X i' then 1 else 0) +
        (if i' < i.castSucc ∧ G.O i' < j then 1 else 0)) +
      (if i' = i.castSucc then
        ((if j ≤ G.X i.castSucc then 1 else 0) + (if G.O i.castSucc < j then 1 else 0))
        else 0) := by
    intro i'
    rcases lt_trichotomy i' i.castSucc with h1 | h1 | h1
    · have h2 : i' < i.succ := h1.trans (Fin.castSucc_lt_succ)
      simp [h1, h2, h1.ne]
    · subst h1
      simp
    · have h2 : ¬ i' < i.succ := by
        rw [Fin.lt_def] at h1 ⊢
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 ⊢
        omega
      simp [h2, not_lt.mpr h1.le, h1.ne']
  rw [Finset.sum_congr rfl fun i' _ => h i', Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The matrix of the monomials `t ^ weight i j` over the field with two elements. -/
noncomputable def weightMatrix : Matrix (Fin n) (Fin n) (ZMod 2)[X] :=
  Matrix.of fun i j => (Polynomial.X : (ZMod 2)[X]) ^ G.weight i j

/-- Over the field with two elements the determinant of the matrix of the monomials
`t ^ weight i j` is the generating polynomial of the weights of the grid states. -/
theorem det_weightMatrix :
    G.weightMatrix.det = ∑ x : Perm (Fin n), (Polynomial.X : (ZMod 2)[X]) ^ G.stateWeight x := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs : (Equiv.Perm.sign σ : ℤˣ) • (∏ i, G.weightMatrix.transpose (σ i) i) =
      ∏ i, G.weightMatrix.transpose (σ i) i := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]
  rw [hs]
  simp only [Matrix.transpose_apply, weightMatrix, Matrix.of_apply]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The matrix obtained from the matrix of the monomials `t ^ weight i j` by subtracting from
every row `t` times the row above it and dividing the result by `1 + t`. -/
noncomputable def reducedMatrix (G : Diagram (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)[X] :=
  Matrix.of fun i j => Fin.cases (1 : (ZMod 2)[X])
    (fun i' : Fin n => Polynomial.X ^ G.weight i'.castSucc j *
      (if G.X i'.castSucc < j ∧ j ≤ G.O i'.castSucc then 1
        else if G.O i'.castSucc < j ∧ j ≤ G.X i'.castSucc then Polynomial.X else 0)) i

/-- The determinant of the matrix of the monomials `t ^ weight i j` is divisible by
`(1 + t) ^ n`, for a diagram of grid number `n + 1`. -/
theorem det_weightMatrix_eq (G : Diagram (n + 1)) :
    G.weightMatrix.det = (1 + Polynomial.X) ^ n * G.reducedMatrix.det := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have h1 : G.weightMatrix.det = (Matrix.of fun i j =>
      (Fin.cases (1 : (ZMod 2)[X]) (fun _ => 1 + Polynomial.X) i : (ZMod 2)[X]) *
        G.reducedMatrix i j).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => Polynomial.X) ?_ ?_
    · intro j
      simp [weightMatrix, reducedMatrix, G.weight_zero]
    · intro i j
      simp only [weightMatrix, reducedMatrix, Matrix.of_apply, Fin.cases_succ]
      rw [G.weight_succ]
      by_cases h3 : j ≤ G.X i.castSucc <;> by_cases h4 : G.O i.castSucc < j
      · simp only [h3, h4, not_lt.mpr h3, if_true, false_and, if_false, and_self]
        linear_combination (-(Polynomial.X ^ (G.weight i.castSucc j + 1))) * h2
      · simp only [h3, h4, not_lt.mpr h3, if_true, false_and, if_false]
        ring
      · simp only [h3, h4, not_le.mpr h4, if_true, if_false, and_false]
        ring
      · simp only [h3, h4, not_le.mp h3, not_lt.mp h4, if_true, if_false, and_self]
        linear_combination (-(Polynomial.X ^ (G.weight i.castSucc j + 1))) * h2
  rw [h1, Matrix.det_mul_column, Fin.prod_univ_succ]
  simp

/-- The matrix over the field with two elements whose first row is constant `1` and whose row
`i + 1` is the indicator function of the horizontal circles that meet the vertical segment of
the link in the column `i`. -/
def segmentMatrix (G : Diagram (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun i j => Fin.cases (1 : ZMod 2)
    (fun i' : Fin n => if (G.X i'.castSucc < j ∧ j ≤ G.O i'.castSucc) ∨
      (G.O i'.castSucc < j ∧ j ≤ G.X i'.castSucc) then 1 else 0) i

/-- The value at `t = 1` of the determinant of the reduced matrix. -/
theorem eval_det_reducedMatrix (G : Diagram (n + 1)) :
    G.reducedMatrix.det.eval 1 = G.segmentMatrix.det := by
  have h := RingHom.map_det (Polynomial.evalRingHom (1 : ZMod 2)) G.reducedMatrix
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [reducedMatrix, segmentMatrix]
  · simp only [reducedMatrix, segmentMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cases_succ, Polynomial.coe_evalRingHom]
    by_cases h3 : G.X i'.castSucc < j ∧ j ≤ G.O i'.castSucc
    · simp [h3]
    · by_cases h4 : G.O i'.castSucc < j ∧ j ≤ G.X i'.castSucc
      · simp [h3, h4]
      · simp [h3, h4]

/-- For a grid diagram of a knot, a function on the rows that takes the same value at the `O`
and at the `X` of every column is constant. -/
theorem eq_of_forall_apply_X_eq_apply_O {α : Type*} (hG : ∀ i j, G.comp i = G.comp j)
    (p : Fin n → α) (hp : ∀ i, p (G.X i) = p (G.O i)) (r r' : Fin n) : p r = p r' := by
  have hnext : ∀ i, p (G.X (G.next i)) = p (G.X i) := fun i => by
    rw [G.next_apply, Equiv.apply_symm_apply, hp]
  have hpow : ∀ (t : ℕ) (i : Fin n), p (G.X ((G.next ^ t) i)) = p (G.X i) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, hnext, ih]
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 (hG (G.X.symm r) (G.X.symm r'))).exists_nat_pow_eq
  have h := hpow t (G.X.symm r)
  rw [ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.symm

/-- For a grid diagram of a knot the determinant of the segment matrix is `1`. -/
theorem det_segmentMatrix (G : Diagram (n + 1)) (hG : ∀ i j, G.comp i = G.comp j) :
    G.segmentMatrix.det = 1 := by
  have hne : G.segmentMatrix.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    -- the partial sums of `v`
    set p : Fin (n + 1) → ZMod 2 := fun r => ∑ j, if j ≤ r then v j else 0 with hp
    have hrow0 : ∑ j, v j = 0 := by
      have h := congrFun hMv 0
      simpa [Matrix.mulVec, dotProduct, segmentMatrix] using h
    have hrow : ∀ i : Fin n, p (G.X i.castSucc) + p (G.O i.castSucc) = 0 := by
      intro i
      have h := congrFun hMv i.succ
      simp only [Matrix.mulVec, dotProduct, segmentMatrix, Matrix.of_apply, Fin.cases_succ,
        Pi.zero_apply] at h
      rw [← h, hp]
      simp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      by_cases h3 : j ≤ G.X i.castSucc <;> by_cases h4 : j ≤ G.O i.castSucc <;>
        simp [h3, h4, not_lt.mpr, not_le.mp, h2]
    have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    have hlast : p (G.X (Fin.last n)) + p (G.O (Fin.last n)) = 0 := by
      have hsum : ∑ i : Fin (n + 1), (p (G.X i) + p (G.O i)) = 0 := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp G.X p, Equiv.sum_comp G.O p]
        exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => hrow i, zero_add] at hsum
      exact hsum
    have hXO : ∀ i, p (G.X i) = p (G.O i) := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · exact h2 _ _ hlast
      · exact h2 _ _ (hrow i')
    have hconst : ∀ r r', p r = p r' := G.eq_of_forall_apply_X_eq_apply_O hG p hXO
    have hplast : p (Fin.last n) = 0 := by
      rw [← hrow0, hp]
      simp only
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos (Fin.le_last j)]
    have hp0 : ∀ r, p r = 0 := fun r => (hconst r (Fin.last n)).trans hplast
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · have h := hp0 0
      rw [hp] at h
      simp only at h
      rw [Finset.sum_eq_single 0] at h
      · simpa using h
      · intro b _ hb
        rw [if_neg]
        exact fun hle => hb (Fin.le_zero_iff.1 hle)
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · have hs := hp0 j'.succ
      have hc := hp0 j'.castSucc
      rw [hp] at hs hc
      simp only at hs hc
      have hsplit : ∑ l : Fin (n + 1), (if l ≤ j'.succ then v l else 0) =
          ∑ l : Fin (n + 1), (if l ≤ j'.castSucc then v l else 0) + v j'.succ := by
        have h : ∀ l : Fin (n + 1), (if l ≤ j'.succ then v l else 0) =
            (if l ≤ j'.castSucc then v l else 0) + (if l = j'.succ then v j'.succ else 0) := by
          intro l
          rcases lt_trichotomy l j'.succ with h1 | h1 | h1
          · have h5 : l ≤ j'.castSucc := by
              rw [Fin.lt_def] at h1
              rw [Fin.le_def]
              simp only [Fin.val_castSucc, Fin.val_succ] at h1 ⊢
              omega
            simp [h1.le, h5, h1.ne]
          · subst h1
            have h5 : ¬ j'.succ ≤ j'.castSucc := not_le.mpr Fin.castSucc_lt_succ
            simp [h5]
          · have h5 : ¬ l ≤ j'.castSucc := by
              rw [Fin.lt_def] at h1
              rw [Fin.le_def]
              simp only [Fin.val_castSucc, Fin.val_succ] at h1 ⊢
              omega
            simp [not_le.mpr h1, h5, h1.ne']
        rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsplit, hc, zero_add] at hs
      exact hs
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hne

end Diagram

/-- Over the field with two elements, for `T` at least the degree of `g`, the coefficient of
`t ^ T` in `(1 + t) ^ k * g * (1 + t + ⋯ + t ^ T) ^ (k + 1)` is the value of `g` at `1`. -/
theorem coeff_one_add_X_pow_mul_mul_geom_sum_pow (g : (ZMod 2)[X]) (k T : ℕ)
    (hT : g.natDegree ≤ T) :
    ((1 + Polynomial.X) ^ k * g *
      (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) ^ (k + 1)).coeff T = g.eval 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hgeom : (1 + Polynomial.X) * (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) =
      1 + Polynomial.X ^ (T + 1) := by
    have h := mul_geom_sum (Polynomial.X : (ZMod 2)[X]) (T + 1)
    linear_combination h + (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j - 1) * h2
  have hpow : ∀ k : ℕ, ∃ q : (ZMod 2)[X],
      (1 + (Polynomial.X : (ZMod 2)[X]) ^ (T + 1)) ^ k = 1 + Polynomial.X ^ (T + 1) * q := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q + 1 + Polynomial.X ^ (T + 1) * q, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := hpow k
  have hrew : (1 + Polynomial.X) ^ k * g *
      (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) ^ (k + 1) =
      g * (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) +
        Polynomial.X ^ (T + 1) *
          (q * g * ∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) := by
    calc (1 + Polynomial.X) ^ k * g *
          (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) ^ (k + 1)
        = ((1 + Polynomial.X) * (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j)) ^ k * g *
            (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) := by rw [mul_pow]; ring
      _ = _ := by rw [hgeom, hq]; ring
  rw [hrew, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hT)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [Polynomial.finsetSum_coeff, one_pow, mul_one]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega)), mul_one]

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The generators `U^m x` of weight `T`: the pairs of a grid state `x` and an exponent vector
`m` such that the weight of `x` plus the sum of the exponents is `T`. -/
def generatorsOfWeight (T : ℕ) : Finset (Perm (Fin n) × (Fin n → ℕ)) :=
  (univ ×ˢ Fintype.piFinset fun _ : Fin n => range (T + 1)).filter
    fun g => G.stateWeight g.1 + ∑ i, g.2 i = T

/-- A pair `(x, m)` is a generator of weight `T` exactly when the weight of `x` plus the sum of
the exponents `m` is `T`. -/
theorem mem_generatorsOfWeight {T : ℕ} {g : Perm (Fin n) × (Fin n → ℕ)} :
    g ∈ G.generatorsOfWeight T ↔ G.stateWeight g.1 + ∑ i, g.2 i = T := by
  unfold generatorsOfWeight
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, fun i => ?_⟩, h⟩⟩
  rw [Finset.mem_range]
  have h1 : g.2 i ≤ ∑ i, g.2 i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The number of the generators of weight `T`, modulo two, is the coefficient of `t ^ T` in the
determinant of the matrix of the monomials `t ^ weight i j` times the `n`-th power of
`1 + t + ⋯ + t ^ T`. -/
theorem card_generatorsOfWeight (T : ℕ) :
    ((G.generatorsOfWeight T).card : ZMod 2) =
      (G.weightMatrix.det *
        (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) ^ n).coeff T := by
  have hpow : (∑ j ∈ range (T + 1), (Polynomial.X : (ZMod 2)[X]) ^ j) ^ n =
      ∑ m ∈ Fintype.piFinset fun _ : Fin n => range (T + 1),
        (Polynomial.X : (ZMod 2)[X]) ^ ∑ i, m i := by
    have h := Finset.prod_univ_sum (fun _ : Fin n => range (T + 1))
      (fun (_ : Fin n) (j : ℕ) => (Polynomial.X : (ZMod 2)[X]) ^ j)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [G.det_weightMatrix, hpow, Finset.sum_mul_sum, ← Finset.sum_product',
    Polynomial.finsetSum_coeff]
  unfold generatorsOfWeight
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← pow_add, Polynomial.coeff_X_pow]
  simp only [eq_comm]

/-- **The number of generators of one weight is odd.**  For a grid diagram of a knot, the number
of the pairs of a grid state `x` and an exponent vector `m` such that the weight of `x` plus the
sum of the exponents is `T` is odd, for all large `T`. -/
theorem exists_forall_odd_card_generatorsOfWeight (hG : ∀ i j, G.comp i = G.comp j)
    (hn : 0 < n) : ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → Odd (G.generatorsOfWeight T).card := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨G.reducedMatrix.det.natDegree, fun T hT => ?_⟩
  rw [← ZMod.natCast_eq_one_iff_odd, G.card_generatorsOfWeight, G.det_weightMatrix_eq,
    coeff_one_add_X_pow_mul_mul_geom_sum_pow _ _ _ hT, G.eval_det_reducedMatrix,
    G.det_segmentMatrix hG]

/-- **The number of generators of one Alexander grading is odd.**  For a grid diagram of a knot
there is an integer `a₀` such that, for every integer `a ≤ a₀`, the generators `U^m x` of
Alexander grading `a` are finite in number, and their number is odd. -/
theorem exists_forall_odd_card_generatorDegree (hG : ∀ i j, G.comp i = G.comp j) (i₀ : Fin n) :
    ∃ a₀ : ℤ, ∀ j : ℕ, ∃ s : Finset (Perm (Fin n) × (Fin n → ℕ)), Odd s.card ∧
      ∀ g, g ∈ s ↔ (G.generatorDegree g).2 = fun _ => ((a₀ - j : ℤ) : ℚ) := by
  obtain ⟨T₀, hT₀⟩ := G.exists_forall_odd_card_generatorsOfWeight hG i₀.pos
  obtain ⟨a₁, ha₁⟩ := G.exists_int_alexander hG 1 (G.comp i₀)
  have hc : ∀ c : G.Component, c = G.comp i₀ := fun c => by
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    exact hG i i₀
  have hcol : ∀ c, G.columns c = univ := fun c => by
    ext i
    simp [G.mem_columns, hc c, hG i i₀]
  refine ⟨a₁ + G.stateWeight 1 - T₀, fun j =>
    ⟨G.generatorsOfWeight (T₀ + j), hT₀ _ (Nat.le_add_right _ _), fun g => ?_⟩⟩
  rw [G.mem_generatorsOfWeight]
  have hA : ∀ c, G.alexander g.1 c = a₁ + G.stateWeight 1 - G.stateWeight g.1 := fun c => by
    have h := G.alexander_add_stateWeight hG g.1 1 c
    rw [hc c, ha₁] at h
    rw [hc c]
    linarith
  constructor
  · intro h
    funext c
    simp only [generatorDegree]
    rw [hcol, hA]
    have h1 : ((G.stateWeight g.1 + ∑ i, g.2 i : ℕ) : ℚ) = ((T₀ + j : ℕ) : ℚ) := by rw [h]
    push_cast at h1 ⊢
    linarith
  · intro h
    have h1 := congrFun h (G.comp i₀)
    simp only [generatorDegree] at h1
    rw [hcol, hA] at h1
    push_cast at h1
    have h2 : ((G.stateWeight g.1 + ∑ i, g.2 i : ℕ) : ℚ) = ((T₀ + j : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2

end Diagram

end Grid

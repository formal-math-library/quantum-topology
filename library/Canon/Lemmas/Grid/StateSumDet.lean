/-
The state sum of a grid diagram as a determinant.
-/
import Canon.Lemmas.Grid.AlexanderCount
import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.BraidWordCount
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The state sum of a grid diagram as a determinant

The state sum of a grid diagram is the sum over the grid states `x` of `(-1) ^ M(x) t ^ A(x)`,
where `M` is the Maslov function and `A` the sum of the Alexander functions of the components.
The sign `(-1) ^ M(x)` is, up to a sign that depends on the diagram only, the sign of the
permutation `x`, and `A(x)` is a constant minus the sum of the positions of the points of `x`
among the strands of the braid of the diagram (`Grid.Diagram.rankBefore`).  So the state sum is
a determinant, and differences of neighbouring columns and rows turn this determinant into
`(u - 1) ^ (n - 1)` times a minor of the jump matrix (`Grid.Diagram.jumpMatrix`), `u = t⁻¹`.

## Main definitions

* `Grid.Diagram.stateSumExponent`: twice the constant `A(x) + ∑ i, rankBefore i (x i)`.

## Main statements

* `Grid.Diagram.negOnePow_maslov`: `(-1) ^ M(x) = (-1) ^ (n + 1) sign(O) sign(x)`.
* `Grid.Diagram.two_mul_totalAlexander`: the sum of the Alexander functions from the positions
  of the points of the state.
* `Grid.Diagram.det_pow_rankBefore`: the determinant of the matrix of the powers
  `u ^ rankBefore i j` is `(u - 1) ^ k` times a minor of the jump matrix.
* `Grid.Diagram.mapDomain_stateSum_eq_det`: the state sum, in the variable `T = t^(1/2)`, is a
  unit times `(T⁻² - 1) ^ k` times the minor of the jump matrix at `u = T⁻²`.
-/

open Finset Equiv LaurentPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The weight of the point on the vertical circle `i` and the horizontal circle `j`, in terms
of the rows met: it is the number of rows met before the column `i` below the row `j`, plus
`i`, minus the number of rows met before the first column below the row `j`. -/
theorem weight_add_rankBefore (G : Diagram n) (i j : Fin n) :
    (G.weight i j : ℤ) + G.rankBefore 0 j = G.rankBefore i j + i := by
  have hi : ∑ i' : Fin n, (if i' < i then (1 : ℤ) else 0) = i := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_gt_eq_Iio,
      Fin.card_Iio]
  have hw : (G.weight i j : ℤ) = ∑ i' : Fin n, (if i' < i then (1 : ℤ) else 0) +
      ∑ a : Fin n, (if G.O a < j ∧ (a : ℕ) < i then (1 : ℤ) else 0) -
      ∑ b : Fin n, (if G.X b < j ∧ (b : ℕ) < i then (1 : ℤ) else 0) := by
    unfold weight
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [Fin.lt_def, Fin.le_def]
    split_ifs <;> omega
  rw [G.rankBefore_cast i j, G.rankBefore_cast 0 j, hw, hi]
  simp only [Nat.not_lt_zero, and_false, if_false, Finset.sum_const_zero]
  ring

/-- Twice the constant `K` with `A(x) + ∑ i, rankBefore i (x i) = K` for every grid state `x`,
where `A` is the sum of the Alexander functions of the components. -/
def stateSumExponent (G : Diagram n) : ℤ :=
  2 * ∑ j : Fin n, (G.rankBefore 0 j : ℤ) +
    pairCount (markPoints G.O univ) (markPoints G.O univ) -
    pairCount (markPoints G.X univ) (markPoints G.X univ) - n + Fintype.card G.Component

/-- The sum of the Alexander functions of the components at a grid state, from the positions
of the points of the state among the rows met before their columns. -/
theorem two_mul_totalAlexander (G : Diagram n) (x : Perm (Fin n)) :
    2 * G.totalAlexander x =
      G.stateSumExponent - 2 * ∑ i : Fin n, (G.rankBefore i (x i) : ℤ) := by
  have h1 := G.pairCount_sub_pairCount_add_stateWeight x
  have h2 : (G.stateWeight x : ℤ) = ∑ i : Fin n, (G.rankBefore i (x i) : ℤ) +
      ∑ i : Fin n, (i : ℤ) - ∑ j : Fin n, (G.rankBefore 0 j : ℤ) := by
    have h3 : ∑ i : Fin n, (G.rankBefore 0 (x i) : ℤ) = ∑ j : Fin n, (G.rankBefore 0 j : ℤ) :=
      Equiv.sum_comp x fun j => (G.rankBefore 0 j : ℤ)
    rw [← h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    unfold stateWeight
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    linarith [G.weight_add_rankBefore i (x i)]
  have h4 := G.sum_alexander x
  rw [← G.totalAlexander_cast x] at h4
  have h5 : ((2 * G.totalAlexander x : ℤ) : ℚ) =
      ((G.stateSumExponent - 2 * ∑ i : Fin n, (G.rankBefore i (x i) : ℤ) : ℤ) : ℚ) := by
    have h6 := congrArg (fun m : ℤ => (m : ℚ)) h1
    have h7 := congrArg (fun m : ℤ => (m : ℚ)) h2
    unfold stateSumExponent
    push_cast at h6 h7 ⊢
    linarith
  exact_mod_cast h5

/-- The Maslov function of the grid state whose points are the lower left corners of the
squares decorated with an `O` is `1 - n`. -/
theorem maslov_O_eq_one_sub (G : Diagram n) : G.maslov G.O = 1 - n := by
  have h : ∀ i j : Fin n, (if i ≤ j ∧ G.O i ≤ G.O j then (1 : ℤ) else 0) =
      (if i < j ∧ G.O i < G.O j then 1 else 0) + if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · have h1 : i ≤ j ↔ i < j := ⟨fun h => lt_of_le_of_ne h hij, le_of_lt⟩
      have h2 : G.O i ≤ G.O j ↔ G.O i < G.O j :=
        ⟨fun h => lt_of_le_of_ne h fun e => hij (G.O.injective e), le_of_lt⟩
      rw [if_neg hij, add_zero]
      exact if_congr (and_congr h1 h2) rfl rfl
  unfold maslov symPairCount
  rw [pairCount_statePoints_statePoints, pairCount_statePoints_markPoints,
    pairCount_markPoints_statePoints, pairCount_markPoints_markPoints]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The sign `(-1) ^ M(x)` of the Maslov function of a grid state `x` is `(-1) ^ (n + 1)` times
the signs of the permutations `O` and `x`. -/
theorem negOnePow_maslov (G : Diagram n) (x : Perm (Fin n)) :
    (G.maslov x).negOnePow = (-1) ^ (n + 1) * Perm.sign G.O * Perm.sign x := by
  have hconst := eq_of_forall_emptyRect (fun y => (G.maslov y).negOnePow * Perm.sign y)
    (fun r => by
      have h1 := G.maslov_src r
      have h2 : Perm.sign r.tgt = -Perm.sign r.src := by
        rw [r.tgt_eq, Perm.sign_mul, Perm.sign_swap r.rect.left_ne_right, mul_neg, mul_one]
      have h3 : (G.maslov r.src).negOnePow = -(G.maslov r.tgt).negOnePow := by
        rw [h1, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_one,
          Int.negOnePow_two_mul, mul_neg, mul_one, mul_one]
      change (G.maslov r.src).negOnePow * Perm.sign r.src =
        (G.maslov r.tgt).negOnePow * Perm.sign r.tgt
      rw [h2, h3, neg_mul, mul_neg]) x G.O
  change (G.maslov x).negOnePow * Perm.sign x = (G.maslov G.O).negOnePow * Perm.sign G.O
    at hconst
  have h4 : ((1 : ℤ) - n).negOnePow = (-1) ^ (n + 1) := by
    have : ((1 : ℤ) - n) = ((n + 1 : ℕ) : ℤ) - 2 * n := by push_cast; ring
    rw [this, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one, Int.negOnePow_def,
      zpow_natCast]
  have h5 : (Perm.sign x : ℤˣ) * Perm.sign x = 1 := Int.units_mul_self _
  calc (G.maslov x).negOnePow = (G.maslov x).negOnePow * Perm.sign x * Perm.sign x := by
        rw [mul_assoc, h5, mul_one]
    _ = (-1) ^ (n + 1) * Perm.sign G.O * Perm.sign x := by
        rw [hconst, G.maslov_O_eq_one_sub, h4]

/-- No row lies below the lowest row. -/
theorem rankBefore_zero {k : ℕ} (G : Diagram (k + 1)) (c : ℕ) : G.rankBefore c 0 = 0 := by
  unfold rankBefore
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  exact absurd h (Fin.not_lt_zero j)

/-- From one row to the next the power of `u` with exponent the number of rows met below grows
by `u - 1` times the entry of the vector of the strands. -/
theorem pow_rankBefore_succ {k : ℕ} (G : Diagram (k + 1)) (u : R) (c : ℕ) (j : Fin k) :
    u ^ G.rankBefore c j.succ =
      (u - 1) * G.strandVec u c j.castSucc + u ^ G.rankBefore c j.castSucc := by
  have h := G.rankBefore_succ_row c j.castSucc (by simp)
  have e : (⟨(j.castSucc : ℕ) + 1, by simp⟩ : Fin (k + 1)) = j.succ := Fin.ext (by simp)
  rw [e] at h
  rw [h, strandVec]
  split_ifs with hm
  · rw [pow_succ]
    ring
  · rw [add_zero, mul_zero, zero_add]

/-- The matrix of the powers of `u` with exponents the numbers of rows met below a row, for
all vertical lines and all rows: its determinant is `(u - 1) ^ k` times the determinant of the
jump matrix without its last row and its last column. -/
theorem det_pow_rankBefore {k : ℕ} (G : Diagram (k + 1)) (u : R) :
    (Matrix.of fun i j : Fin (k + 1) => u ^ G.rankBefore i j).det =
      (u - 1) ^ k * ((G.jumpMatrix u).submatrix Fin.castSucc Fin.castSucc).det := by
  -- the matrix with first column `1` and the vectors of the strands in the other columns
  set Y : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j =>
    Fin.cases (1 : R) (fun j' : Fin k => G.strandVec u i j'.castSucc) j with hY
  have h1 : (Matrix.of fun i j : Fin (k + 1) => u ^ G.rankBefore i j).det =
      (Matrix.of fun i j : Fin (k + 1) =>
        (Fin.cases (1 : R) (fun _ : Fin k => u - 1) j : R) * Y i j).det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) (fun i => ?_)
      (fun i j => ?_)
    · simp only [Matrix.of_apply, hY, Fin.cases_zero, mul_one, G.rankBefore_zero, pow_zero]
    · simp only [Matrix.of_apply, hY, Fin.cases_succ, one_mul]
      exact G.pow_rankBefore_succ u i j
  have h2 : Y.det = (Matrix.of fun i j : Fin (k + 1) =>
      (Fin.cases (Y 0 j) (fun i' : Fin k => Y i'.succ j - Y i'.castSucc j) i : R)).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => ?_)
      (fun i j => ?_)
    · simp only [Matrix.of_apply, Fin.cases_zero]
    · simp only [Matrix.of_apply, Fin.cases_succ, one_mul, sub_add_cancel]
  rw [h1, Matrix.det_mul_row, Fin.prod_univ_succ, h2, Matrix.det_succ_column_zero,
    Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Matrix.of_apply, Fin.val_zero, pow_zero, hY, sub_self, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rfl

/-- The generating function of the numbers `∑ i, rankBefore i (x i)` over the grid states `x`,
with the signs of the permutations `x`, is a determinant. -/
theorem sum_sign_smul_prod_pow_rankBefore (G : Diagram n) (u : R) :
    ∑ x : Perm (Fin n), ((Perm.sign x : ℤˣ) : ℤ) • ∏ i : Fin n, u ^ G.rankBefore i (x i) =
      (Matrix.of fun i j : Fin n => u ^ G.rankBefore i j).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Units.smul_def]
  rfl

/-- **The state sum as a determinant.**  The state sum of a grid diagram of grid number `k + 1`,
with all exponents doubled, is `(-1) ^ k sign(O)` times a power of `T` times `(T⁻² - 1) ^ k`
times the determinant of the jump matrix at `u = T⁻²` without its last row and its last
column. -/
theorem mapDomain_stateSum_eq_det {k : ℕ} (G : Diagram (k + 1)) :
    AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) G.stateSum =
      ((-1) ^ k * ((Perm.sign G.O : ℤˣ) : ℤ)) • (T G.stateSumExponent * (T (-2) - 1) ^ k *
        ((G.jumpMatrix (T (-2) : ℤ[T;T⁻¹])).submatrix Fin.castSucc Fin.castSucc).det) := by
  have hterm : ∀ x : Perm (Fin (k + 1)),
      AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i)
        (((G.maslov x).negOnePow : ℤ) • (T (G.totalAlexander x) : ℤ[T;T⁻¹])) =
      ((-1) ^ k * ((Perm.sign G.O : ℤˣ) : ℤ)) • (T G.stateSumExponent *
        (((Perm.sign x : ℤˣ) : ℤ) • ∏ i : Fin (k + 1),
          (T (-2) : ℤ[T;T⁻¹]) ^ G.rankBefore i (x i))) := by
    intro x
    rw [← mapDomainRingHom_mulLeft_two_apply, map_zsmul, mapDomainRingHom_mulLeft_two_apply,
      mapDomain_two_mul_T, G.two_mul_totalAlexander x, G.negOnePow_maslov x]
    have h1 : (T (G.stateSumExponent - 2 * ∑ i : Fin (k + 1), (G.rankBefore i (x i) : ℤ)) :
        ℤ[T;T⁻¹]) = T G.stateSumExponent *
          ∏ i : Fin (k + 1), (T (-2) : ℤ[T;T⁻¹]) ^ G.rankBefore i (x i) := by
      rw [Finset.prod_pow_eq_pow_sum, T_pow, ← T_add]
      congr 1
      push_cast
      ring
    rw [h1, mul_smul_comm, smul_smul]
    congr 1
    push_cast
    rw [pow_succ, pow_succ]
    ring
  unfold stateSum
  rw [← mapDomainRingHom_mulLeft_two_apply, map_sum]
  simp only [mapDomainRingHom_mulLeft_two_apply, hterm]
  rw [← Finset.smul_sum, ← Finset.mul_sum, G.sum_sign_smul_prod_pow_rankBefore,
    G.det_pow_rankBefore, mul_assoc]

end Diagram

end Grid

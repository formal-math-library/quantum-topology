/-
The coordinates of the triple of flags given by the matrix of a snake.
-/
import Canon.Lemmas.Links2.FlagTriangle.SnakeMinors

/-!
# The vertex functions of the matrix of a snake

The standard flag, the opposite flag and the flag given by the matrix of a snake form a triple whose
minors are products of the coordinates of the snake, up to a factor which depends only on the part
of the first flag.  So the triple is generic, and its vertex functions are the coordinates.

## Main statements

* `Published2.FlagTriangle.isGenericTriple_snake`
* `Published2.FlagTriangle.vertexCoordinate_snake`
-/

open HigherTeichmuller Matrix FockGoncharov
open scoped MatrixGroups

namespace Published2.FlagTriangle

variable {K : Type*} [Field K] {n : ℕ}

theorem antidiagonalSign_mulVec {k : ℕ} (hk : k ≤ n) :
    (antidiagonalSign : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k =
      (-1 : K) ^ k • unitVec K n (n - k) := by
  rw [← colVec_eq, colVec, dif_pos (Nat.lt_succ_of_le hk)]
  ext j
  have hj : j.rev = (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ↔ (j : ℕ) = n - k := by
    simp only [Fin.ext_iff, Fin.val_rev]
    omega
  simp [antidiagonalSign, unitVec, Matrix.mul_apply, Matrix.diagonal_apply, hj]

theorem antidiagonalSign_inv_mulVec {k : ℕ} (hk : k ≤ n) :
    (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k =
      (-1 : K) ^ (n - k) • unitVec K n (n - k) := by
  have h := antidiagonalSign_mulVec (K := K) (n := n) (k := n - k) (by omega)
  rw [show n - (n - k) = k by omega] at h
  have h2 := congrArg (fun v => (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_smul] at h2
  rw [h2, smul_smul, ← pow_add, Even.neg_one_pow ⟨n - k, rfl⟩, one_smul]

/-- The minor that compares the standard flag with the opposite one. -/
def oppositeMinor (K : Type*) [Field K] (n a : ℕ) : K :=
  rowsDet (prefixCols (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 a ++
    (List.range (n + 1 - a)).map (unitVec K n))

theorem oppositeMinor_ne_zero {a : ℕ} (ha : a ≤ n + 1) : oppositeMinor K n a ≠ 0 := by
  induction a with
  | zero =>
    have h : rowsMatrix ((List.range (n + 1)).map (unitVec K n)) = 1 := by
      ext i j
      simp [rowsMatrix, unitVec, List.getD_eq_getElem?_getD, List.getElem?_range i.2,
        Matrix.one_apply, Fin.ext_iff, eq_comm]
    simp [oppositeMinor, rowsDet, h]
  | succ a ih =>
    have h1 := rowsDet_replace (prefixCols (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 a)
      ((List.range (n - a)).map (unitVec K n)) (by simp; omega)
      (v := colVec (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 a) (w := unitVec K n (n - a))
      (t := (-1) ^ (n - a)) (by
        rw [colVec_eq, antidiagonalSign_inv_mulVec (by omega), sub_self]
        exact zero_mem _)
    have h2 := rowsDet_move (prefixCols (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 a)
      ((List.range (n - a)).map (unitVec K n)) [] (unitVec K n (n - a)) (by simp; omega)
    rw [List.append_nil] at h2
    have h3 := ih (by omega)
    rw [oppositeMinor, show n + 1 - a = n - a + 1 by omega, List.range_succ, List.map_append,
      List.map_singleton] at h3
    rw [oppositeMinor, prefixCols_succ, List.append_assoc, List.singleton_append,
      show n + 1 - (a + 1) = n - a by omega, h1, h2]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h3)

theorem snakeMinor_ne_zero (X : ℕ → ℕ → ℕ → Kˣ) (b c : ℕ) : snakeMinor X n b c ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    stripWeight_ne_zero _ _) (Finset.prod_ne_zero_iff.2 fun _ _ => stripsWeight_ne_zero _ _ _)

theorem prefixCols_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : ℕ) :
    prefixCols A c = (List.range c).map fun l => A *ᵥ unitVec K n l :=
  List.map_congr_left fun l _ => colVec_eq A l

/-- The minors of the triple of flags of a snake. -/
theorem wedgeMinor_snake (X : ℕ → ℕ → ℕ → Kˣ) (a : Fin 3 → ℕ) (h : a 0 + a 1 + a 2 = n + 1) :
    wedgeMinor (colFrames ![1, antidiagonalSign (n := n), antidiagonalSign * snakeTransition X]) a =
      (antidiagonalSign : GL (Fin (n + 1)) K).1.det *
        (snakeMinor X n (a 1) (a 2) * oppositeMinor K n (a 0)) := by
  have h1 : ![1, antidiagonalSign (n := n), antidiagonalSign * snakeTransition X] =
      fun i => antidiagonalSign * ![antidiagonalSign⁻¹, 1, snakeTransition X] i := by
    funext i
    fin_cases i <;> simp
  have h2 := rowsDet_snake X (b := a 1) (c := a 2)
    (prefixCols (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 (a 0)) (by simp; omega)
    fun k hk hkn => ?_
  · rw [h1, wedgeMinor_mul_left, wedgeMinor_three _ _ h, oppositeMinor,
      show n + 1 - a 0 = a 1 + a 2 by omega, ← h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_one,
      prefixCols_eq _ (a 1), prefixCols_eq _ (a 2), Matrix.one_mulVec]
  · have h3 : unitVec K n k = (-1 : K) ^ k •
        colVec (antidiagonalSign⁻¹ : GL (Fin (n + 1)) K).1 (n - k) := by
      rw [colVec_eq, antidiagonalSign_inv_mulVec (by omega), show n - (n - k) = k by omega,
        smul_smul, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (colVec_mem_prefixCols _ (by omega)))

theorem det_antidiagonalSign_ne_zero : (antidiagonalSign : GL (Fin (n + 1)) K).1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (antidiagonalSign : GL (Fin (n + 1)) K).isUnit).ne_zero

/-- The triple of flags of a snake is generic. -/
theorem isGenericTriple_snake (X : ℕ → ℕ → ℕ → Kˣ) :
    IsGenericTriple fun i =>
      (![1, antidiagonalSign (n := n), antidiagonalSign * snakeTransition X] i :
        Flag K (n + 1)) := by
  refine (isGenericTriple_mk_iff _).2 fun a h => ?_
  rw [Fin.sum_univ_three] at h
  rw [wedgeMinor_snake X a h]
  exact mul_ne_zero det_antidiagonalSign_ne_zero (mul_ne_zero (snakeMinor_ne_zero _ _ _)
    (oppositeMinor_ne_zero (by omega)))

private theorem snakeMinor_ratio (X : ℕ → ℕ → ℕ → Kˣ) {a b c : ℕ} (h : a + b + c + 2 = n) :
    snakeMinor X n (b + 2) (c + 1) * snakeMinor X n b (c + 2) * snakeMinor X n (b + 1) c =
      X a c b * (snakeMinor X n b (c + 1) * snakeMinor X n (b + 2) c *
        snakeMinor X n (b + 1) (c + 2)) := by
  have h1 := stripsWeight_eq_mul X (show b < n by omega) (b + 1 + c)
  have h2 := stripsWeight_eq_mul X (show b + 1 < n by omega) (b + 2 + c)
  have h3 := stripWeight_eq_mul (stripCoord X n b) (show b + c < n - 1 by omega)
  have h4 : (stripCoord X n b (b + c) : K) = X a c b := by
    rw [stripCoord, show n - 2 - (b + c) = a by omega, show b + c - b = c by omega]
  rw [h4, show b + c + 1 = b + 1 + c by omega] at h3
  rw [max_eq_left (by omega), show b + 1 + c - 1 = b + c by omega, h3] at h1
  rw [max_eq_left (by omega), show b + 2 + c - 1 = b + 1 + c by omega] at h2
  simp only [snakeMinor, Finset.prod_range_succ _ b, Finset.prod_range_succ _ (b + 1),
    Finset.prod_range_succ _ c, Finset.prod_range_succ _ (c + 1),
    show b + (c + 1) = b + 1 + c by omega, show b + 1 + (c + 1) = b + 2 + c by omega, h1, h2, h3]
  ring

/-- The vertex functions of the triple of flags of a snake are its coordinates, with the second and
the third index exchanged. -/
theorem vertexCoordinate_snake (X : ℕ → ℕ → ℕ → Kˣ) {a b c : ℕ} (h : a + b + c + 2 = n) :
    vertexCoordinate (fun i =>
      (![1, antidiagonalSign (n := n), antidiagonalSign * snakeTransition X] i : Flag K (n + 1)))
      ![a + 1, b + 1, c + 1] = X a c b := by
  have hs : ∀ (v : Fin 3 → ℕ) (i j k : ℕ), v = ![i, j, k] → i + j + k = n + 1 →
      wedgeMinor (colFrames ![1, antidiagonalSign (n := n),
        antidiagonalSign * snakeTransition X]) v =
        (antidiagonalSign : GL (Fin (n + 1)) K).1.det *
          (snakeMinor X n j k * oppositeMinor K n i) := by
    rintro v i j k rfl h
    exact wedgeMinor_snake X ![i, j, k] h
  have key := snakeMinor_ratio X (a := a) (b := b) (c := c) h
  have hd := det_antidiagonalSign_ne_zero (K := K) (n := n)
  have hm := snakeMinor_ne_zero (n := n) X
  have ho := fun i (hi : i ≤ n + 1) => oppositeMinor_ne_zero (K := K) hi
  rw [vertexCoordinate_mk, vertexXRatio]
  simp only
  rw [hs _ a (b + 2) (c + 1) (by ext i; fin_cases i <;> rfl) (by omega),
    hs _ (a + 1) b (c + 2) (by ext i; fin_cases i <;> rfl) (by omega),
    hs _ (a + 2) (b + 1) c (by ext i; fin_cases i <;> rfl) (by omega),
    hs _ (a + 2) b (c + 1) (by ext i; fin_cases i <;> rfl) (by omega),
    hs _ (a + 1) (b + 2) c (by ext i; fin_cases i <;> rfl) (by omega),
    hs _ a (b + 1) (c + 2) (by ext i; fin_cases i <;> rfl) (by omega), div_eq_iff]
  · linear_combination (antidiagonalSign : GL (Fin (n + 1)) K).1.det ^ 3 * oppositeMinor K n a *
      oppositeMinor K n (a + 1) * oppositeMinor K n (a + 2) * key
  · simp only [ne_eq, mul_eq_zero, not_or, hd, hm, not_false_eq_true, true_and]
    exact ⟨⟨ho _ (by omega), ho _ (by omega)⟩, ho _ (by omega)⟩

end Published2.FlagTriangle

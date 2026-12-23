import Canon.Lemmas.Ptolemy.Hexagon.PairFrame
import Canon.Published2.CounterDiagonal.Decomposition

/-!
# The frame of a pair of matrices and the counter-diagonal form

The proofs attach to two matrices `A` and `B` in general position the frame
`Ptolemy.pairFrame A B` of the first towards the second. It is `A * x`, where `x` is the official
left unipotent factor of the generic matrix `A⁻¹ * B`, `Published2.CounterDiagonal.leftFactor`.

## Main results

* `Published2.Links.CounterDiagonal.pairDet_eq`, `isGeneric_iff`: general position.
* `Published2.Links.CounterDiagonal.pairFrame_eq`: the frame.
-/

open Matrix Ptolemy Published2.CounterDiagonal

namespace Published2.Links.CounterDiagonal

variable {K : Type*} [Field K] {n : ℕ}

/-- The part of `C` in the lower left corner with the first `n - j` columns. -/
private def corner (C : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    Matrix (Fin (n - j)) (Fin (n - j)) K :=
  C.submatrix (fun r : Fin (n - j) => ⟨j + r, by omega⟩) (Fin.castLE (n.sub_le j))

/-- The determinant of the first `j` columns of `A` and the first `n - j` columns of `B` is that of
`A` times the minor in the lower left corner of `A⁻¹ * B`. -/
theorem pairDet_eq {A B : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) (j : Fin n) :
    pairDet A B j (n - j) = A.det * ((A⁻¹ * B).submatrix (fun r : Fin (n - j) => ⟨j + r, by omega⟩)
      (Fin.castLE (n.sub_le j))).det := by
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  let M : Matrix (Fin n) (Fin n) K := A⁻¹ * pairBasis A B j
  have hM : pairBasis A B j = A * M := (Matrix.mul_nonsing_inv_cancel_left _ _ hA').symm
  have h₁ : ∀ i l : Fin n, l < j → M i l = if i = l then 1 else 0 := fun i l hl => by
    have : ∀ k, pairBasis A B j k l = A k l := fun k => by
      simp [pairBasis, blockCol, show (l : ℕ) < j from hl, colSeq_apply _ l.2]
    simp only [M, Matrix.mul_apply, this]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hA', Matrix.one_apply]
  have h₂ : ∀ i l : Fin n, ∀ h : j ≤ l, M i l = (A⁻¹ * B) i ⟨l - j, by omega⟩ := fun i l hl => by
    have hl' : (j : ℕ) ≤ l := hl
    have : ∀ k, pairBasis A B j k l = B k ⟨l - j, by omega⟩ := fun k => by
      simp [pairBasis, blockCol, not_lt.2 hl',
        colSeq_apply _ (show (l : ℕ) - j < n by omega)]
    simp only [M, Matrix.mul_apply, this]
  rw [← det_pairBasis, hM, det_mul, twoBlockTriangular_det M (fun i => i < j) fun i hi l hl => by
    rw [h₁ i l hl, if_neg (fun e : i = l => hi (e ▸ hl))]]
  have e₁ : M.toSquareBlockProp (fun i => i < j) = 1 := by
    ext i l
    simp [toSquareBlockProp_def, h₁ _ _ l.2, Matrix.one_apply, Subtype.ext_iff]
  let e : Fin (n - j) ≃ {i : Fin n // ¬ i < j} :=
    { toFun r := ⟨⟨j + r, by omega⟩, by simp [Fin.lt_def]⟩
      invFun i := ⟨i.1 - j, by have := i.1.2; omega⟩
      left_inv r := by simp
      right_inv i := by
        have : (j : ℕ) ≤ i.1 := not_lt.1 i.2
        ext
        simp [this] }
  rw [e₁, det_one, one_mul, ← det_submatrix_equiv_self e]
  congr 2
  ext r s
  have hs : (j : ℕ) + s < n := by omega
  simp [toSquareBlockProp_def, e, h₂ _ ⟨j + s, hs⟩ (Nat.le_add_right _ _)]
  rfl

/-- All `n` columns of `A` and none of `B`. -/
private theorem pairDet_self (A B : Matrix (Fin n) (Fin n) K) : pairDet A B n (n - n) = A.det := by
  rw [← det_pairBasis]
  congr 1
  ext i l
  simp [pairBasis, blockCol, colSeq_apply _ l.2]

/-- Two matrices are in general position in the sense of the proofs exactly when `A⁻¹ * B` is
generic in the official sense. -/
theorem isGeneric_iff {A B : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    IsGeneric (A⁻¹ * B) ↔ ∀ a b, a + b = n → pairDet A B a b ≠ 0 := by
  constructor
  · intro h a b hab
    obtain rfl : b = n - a := by omega
    rcases (show a ≤ n by omega).eq_or_lt with rfl | ha
    · exact (pairDet_self A B).trans_ne hA
    · exact (pairDet_eq hA ⟨a, ha⟩).trans_ne (mul_ne_zero hA (h _))
  · intro h j hj
    refine h j (n - j) (by omega) ?_
    rw [pairDet_eq hA, hj, mul_zero]

/-- The columns of the left factor are combinations of the leading columns of the matrix. -/
private theorem exists_leftFactor_eq_mul (C : Matrix (Fin n) (Fin n) K) :
    ∃ Y : Matrix (Fin n) (Fin n) K, (∀ c j : Fin n, n - j ≤ (c : ℕ) → Y c j = 0) ∧
      leftFactor C = C * Y := by
  refine ⟨Matrix.of fun c j => if h : (c : ℕ) < n - j then
    (corner C j).adjugate ⟨c, h⟩ ⟨0, by omega⟩ / (corner C j).det else 0,
    fun c j h => by simp [not_lt.2 h], ?_⟩
  ext i j
  have hj : 0 < n - j := by omega
  rw [leftFactor, Matrix.of_apply, Matrix.det_eq_sum_mul_adjugate_row (C.submatrix
      (fun r : Fin (n - j) => if (r : ℕ) = 0 then i else ⟨j + r, by omega⟩)
      (Fin.castLE (n.sub_le j))) ⟨0, hj⟩, Finset.sum_div, Matrix.mul_apply]
  refine Fintype.sum_of_injective (Fin.castLE (n.sub_le j)) (Fin.castLE_injective _) _ _
    (fun c hc => ?_) fun c => ?_
  · have : ¬(c : ℕ) < n - j := fun h => hc ⟨⟨c, h⟩, rfl⟩
    simp [this]
  · have hc : ((Fin.castLE (n.sub_le j) c : Fin n) : ℕ) < n - j := c.2
    rw [mul_div_assoc, Matrix.of_apply, dif_pos hc, Matrix.adjugate_apply, Matrix.adjugate_apply]
    congr 3
    ext r s
    by_cases hr : r = ⟨0, hj⟩
    · subst hr
      simp
    · have : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
      simp [hr, this, corner]

/-- **The frame of `A` towards `B` is `A` times the official left factor** of `A⁻¹ * B`, for all
matrices in general position. -/
theorem pairFrame_eq {A B : Matrix (Fin n) (Fin n) K} (h : ∀ a b, a + b = n → pairDet A B a b ≠ 0) :
    pairFrame A B = A * leftFactor (A⁻¹ * B) := by
  have hA : A.det ≠ 0 := (pairDet_self A B).symm.trans_ne (h _ _ (by simp))
  have hC := (isGeneric_iff hA).2 h
  set C := A⁻¹ * B with hCdef
  obtain ⟨Y, hY, hCY⟩ := exists_leftFactor_eq_mul C
  have hB : A * leftFactor C = B * Y := by
    rw [hCY, hCdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mul]
  refine (eq_pairFrame h _ (fun r hr => colSeq_sub_mem_span ⟨_, ⟨?_, ?_⟩, rfl⟩ hr)
    fun r hr => ?_).symm
  · intro i j hij
    have hij' : (j : ℕ) < i := hij
    rw [leftFactor, Matrix.of_apply, div_eq_zero_iff]
    refine .inl (Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨i - j, by omega⟩) ?_ ?_)
    · simp only [ne_eq, Fin.mk.injEq]
      omega
    · ext c
      have h1 : (i : ℕ) - j ≠ 0 := by omega
      have h2 : (j : ℕ) + (i - j) = i := by omega
      simp [h1, h2]
  · intro j
    rw [leftFactor, Matrix.of_apply]
    have : (fun r : Fin (n - j) => if (r : ℕ) = 0 then j else ⟨j + r, by omega⟩) =
        fun r : Fin (n - j) => ⟨j + r, by omega⟩ := by
      funext r
      split_ifs with h
      · exact Fin.ext (by simp [h])
      · rfl
    rw [this, div_self (hC j)]
  · have e : colSeq (A * leftFactor C) r = ∑ c : Fin n, Y c ⟨r, hr⟩ • colSeq B c := by
      rw [hB]
      funext i
      simp [colSeq_apply _ hr, colSeq_apply, mul_apply, mul_comm]
    rw [e]
    refine sum_mem fun c _ => ?_
    by_cases hc : (c : ℕ) < n - r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · rw [hY c ⟨r, hr⟩ (not_lt.1 hc), zero_smul]
      exact zero_mem _

end Published2.Links.CounterDiagonal

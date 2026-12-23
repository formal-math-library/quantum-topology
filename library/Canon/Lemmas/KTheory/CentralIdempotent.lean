/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.NonUnitalMap
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Equivariant idempotents and central idempotents of the algebra

Let `d` be a central idempotent of the algebra `R` that the group fixes.  For an equivariant
idempotent matrix `e` over `R` the matrix `e d` is again an equivariant idempotent, with the
same representation; its image is the part of the image of `e` on which `d` acts as the
identity.  If `c` is the complementary idempotent, `d + c = 1`, the image of `e` is the direct
sum of the images of `e d` and `e c`, so that `[e] = [e d] + [e c]` in the equivariant `K_0`.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Semiring R]

/-- Multiplying the entries of a product of matrices by `d` on the right is multiplying those
of the second factor. -/
theorem map_mul_right_mul {l m n : ℕ} (M : Matrix (Fin l) (Fin m) R)
    (N : Matrix (Fin m) (Fin n) R) (d : R) :
    (M * N).map (· * d) = M * N.map (· * d) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

/-- For a central element `d`, multiplying the entries of a product of matrices by `d` is
multiplying those of the first factor. -/
theorem map_mul_right_mul_of_central {l m n : ℕ} (M : Matrix (Fin l) (Fin m) R)
    (N : Matrix (Fin m) (Fin n) R) (d : R) (hd : ∀ r, r * d = d * r) :
    (M * N).map (· * d) = M.map (· * d) * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, hd, ← mul_assoc]

/-- For a central element `d`, the product of two matrices with entries multiplied by `d` and
by `c` is the product of the matrices with entries multiplied by `d c`. -/
theorem map_mul_right_mul_map_mul_right {l m n : ℕ} (M : Matrix (Fin l) (Fin m) R)
    (N : Matrix (Fin m) (Fin n) R) (d c : R) (hd : ∀ r, r * d = d * r) :
    M.map (· * d) * N.map (· * c) = (M * N).map (· * (d * c)) := by
  rw [← map_mul_right_mul_of_central _ _ d hd, ← map_mul_right_mul]
  ext i j
  simp only [Matrix.map_apply, mul_assoc, hd c]

variable [Algebra ℂ R] {α : G →* (R →ₐ[ℂ] R)}

namespace EquivariantIdempotent

/-- The equivariant idempotent `e d`, for an equivariant idempotent with matrix `e` and a
central idempotent `d` of the algebra that the group fixes: each entry of the matrix is
multiplied by `d`, and the representation is kept. -/
def mulCentral (P : EquivariantIdempotent α) (d : R) (hd : d * d = d)
    (hdz : ∀ r, r * d = d * r) (hα : ∀ g, α g d = d) : EquivariantIdempotent α where
  rank := P.rank
  rep := P.rep
  continuous_rep := P.continuous_rep
  matrix := P.matrix.map (· * d)
  isIdempotentElem := by
    rw [IsIdempotentElem, map_mul_right_mul_map_mul_right _ _ d d hdz, hd,
      P.isIdempotentElem.eq]
  equivariant g := by
    have h : (P.matrix.map (· * d)).map (α g) = (P.matrix.map (α g)).map (· * d) := by
      ext i j
      simp only [Matrix.map_apply, map_mul, hα]
    rw [h, ← map_mul_right_mul, P.equivariant g, map_mul_right_mul_of_central _ _ d hdz]

/-- The matrix of `e d` is the matrix `e` with each entry multiplied by `d`. -/
theorem mulCentral_matrix (P : EquivariantIdempotent α) (d : R) (hd : d * d = d)
    (hdz : ∀ r, r * d = d * r) (hα : ∀ g, α g d = d) :
    (P.mulCentral d hd hdz hα).matrix = P.matrix.map (· * d) :=
  rfl

/-- For complementary central idempotents `d` and `c` that the group fixes, an equivariant
idempotent `e` is equivalent to the direct sum of `e d` and `e c`. -/
theorem equivalent_sum_mulCentral (P : EquivariantIdempotent α) (d c : R) (hd : d * d = d)
    (hc : c * c = c) (hdc : d * c = 0) (hcd : c * d = 0) (h1 : d + c = 1)
    (hdz : ∀ r, r * d = d * r) (hcz : ∀ r, r * c = c * r) (hαd : ∀ g, α g d = d)
    (hαc : ∀ g, α g c = c) :
    P.Equivalent ((P.mulCentral d hd hdz hαd).sum (P.mulCentral c hc hcz hαc)) := by
  have hdd : P.matrix.map (· * d) * P.matrix.map (· * d) = P.matrix.map (· * d) :=
    (P.mulCentral d hd hdz hαd).isIdempotentElem.eq
  have hcc : P.matrix.map (· * c) * P.matrix.map (· * c) = P.matrix.map (· * c) :=
    (P.mulCentral c hc hcz hαc).isIdempotentElem.eq
  have hdc' : P.matrix.map (· * d) * P.matrix.map (· * c) = 0 := by
    rw [map_mul_right_mul_map_mul_right _ _ d c hdz, hdc]
    ext i j
    simp only [Matrix.map_apply, mul_zero, Matrix.zero_apply]
  have hcd' : P.matrix.map (· * c) * P.matrix.map (· * d) = 0 := by
    rw [map_mul_right_mul_map_mul_right _ _ c d hcz, hcd]
    ext i j
    simp only [Matrix.map_apply, mul_zero, Matrix.zero_apply]
  have hsum : P.matrix.map (· * d) + P.matrix.map (· * c) = P.matrix := by
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, ← mul_add, h1, mul_one]
  have hed : ∀ g, (P.rep g).map (algebraMap ℂ R) * (P.matrix.map (· * d)).map (α g) =
      P.matrix.map (· * d) * (P.rep g).map (algebraMap ℂ R) :=
    (P.mulCentral d hd hdz hαd).equivariant
  have hec : ∀ g, (P.rep g).map (algebraMap ℂ R) * (P.matrix.map (· * c)).map (α g) =
      P.matrix.map (· * c) * (P.rep g).map (algebraMap ℂ R) :=
    (P.mulCentral c hc hcz hαc).equivariant
  have hvu : (fromCols (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix id
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm *
      (fromRows (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm id = P.matrix := by
    rw [submatrix_mul_equiv, fromCols_mul_fromRows, hdd, hcc, hsum, submatrix_id_id]
  have huv : (fromRows (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm id *
      (fromCols (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix id
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (P.matrix.map (· * d)) 0 0 (P.matrix.map (· * c))) := by
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols, hdd, hcc, hdc',
      hcd']
    rfl
  have hu : ∀ g, (reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (P.rep g) 0 0 (P.rep g))).map (algebraMap ℂ R) *
      ((fromRows (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm id).map (α g) =
      (fromRows (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm id *
      (P.rep g).map (algebraMap ℂ R) := fun g => by
    rw [reindex_apply, ← submatrix_map, ← submatrix_map, fromBlocks_map, fromRows_map,
      Matrix.map_zero _ (map_zero _), submatrix_mul_equiv, fromBlocks_mul_fromRows,
      Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add, hed g, hec g, ← fromRows_mul,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  have hv : ∀ g, (P.rep g).map (algebraMap ℂ R) *
      ((fromCols (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix id
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm).map (α g) =
      (fromCols (P.matrix.map (· * d)) (P.matrix.map (· * c))).submatrix id
        (finSumFinEquiv (m := P.rank) (n := P.rank)).symm *
      (reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (P.rep g) 0 0 (P.rep g))).map (algebraMap ℂ R) := fun g => by
    rw [reindex_apply, ← submatrix_map, ← submatrix_map, fromBlocks_map, fromCols_map,
      Matrix.map_zero _ (map_zero _), submatrix_mul_equiv, fromCols_mul_fromBlocks,
      Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, ← hed g, ← hec g, ← mul_fromCols,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  exact ⟨_, _, hvu, huv, hu, hv⟩

end EquivariantIdempotent

namespace equivariantK0

/-- For complementary central idempotents `d` and `c` that the group fixes, the class of an
equivariant idempotent `e` is the sum of the classes of `e d` and `e c`. -/
theorem of_eq_of_mulCentral_add (P : EquivariantIdempotent α) (d c : R) (hd : d * d = d)
    (hc : c * c = c) (hdc : d * c = 0) (hcd : c * d = 0) (h1 : d + c = 1)
    (hdz : ∀ r, r * d = d * r) (hcz : ∀ r, r * c = c * r) (hαd : ∀ g, α g d = d)
    (hαc : ∀ g, α g c = c) :
    of P = of (P.mulCentral d hd hdz hαd) + of (P.mulCentral c hc hcz hαc) := by
  rw [← of_sum]
  exact of_eq_of_equivalent
    (P.equivalent_sum_mulCentral d c hd hc hdc hcd h1 hdz hcz hαd hαc)

end equivariantK0

end KTheory

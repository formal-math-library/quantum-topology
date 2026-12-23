import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The dimensions of the spaces of skew-symmetric and of symmetric matrices

Over a field of characteristic zero, the skew-symmetric matrices with rows and columns in a type
with `c` elements, which form the Lie algebra `so`, have dimension `c (c - 1) / 2`: such a matrix
is given by its entries above the diagonal.  The symmetric matrices, the kernel of `A ↦ A - Aᵀ`,
make up the rest of the dimension `c²` of all matrices.
-/

open Matrix

namespace LieSuperalgebraB

variable (F : Type*) [Field F]

/-- A skew-symmetric matrix with rows and columns in `Fin m` is given by its entries above the
diagonal, one for each pair `i < j`. -/
noncomputable def soEquiv [CharZero F] (m : ℕ) :
    LieAlgebra.Orthogonal.so (Fin m) F ≃ₗ[F] ((Σ j : Fin m, Fin j) → F) where
  toFun A := fun p => A.1 (Fin.castLE p.1.is_lt.le p.2) p.1
  map_add' := fun A B => rfl
  map_smul' := fun c A => rfl
  invFun f := ⟨Matrix.of fun i j =>
    if h : i < j then f ⟨j, ⟨i, h⟩⟩ else if h' : j < i then -f ⟨i, ⟨j, h'⟩⟩ else 0, by
      rw [LieAlgebra.Orthogonal.mem_so]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt_of_gt h]
      · simp
      · simp [h, not_lt_of_gt h]⟩
  left_inv A := by
    have hA : (A.1)ᵀ = -A.1 := (LieAlgebra.Orthogonal.mem_so _ _ _).1 A.2
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · have h1 := congrFun (congrFun hA i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
      simp only [lt_self_iff_false, dite_false]
      exact (self_eq_neg.1 h1).symm
    · have h1 := congrFun (congrFun hA i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
      simp [h, not_lt_of_gt h, h1]
  right_inv f := by
    funext p
    obtain ⟨j, i⟩ := p
    have h : Fin.castLE j.is_lt.le i < j := i.is_lt
    simp [h]

/-- The dimension of the skew-symmetric matrices of size `m` is `m (m - 1) / 2`. -/
theorem finrank_so_fin [CharZero F] (m : ℕ) :
    Module.finrank F (LieAlgebra.Orthogonal.so (Fin m) F) = m * (m - 1) / 2 := by
  rw [(soEquiv F m).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id]

/-- Renaming the rows and columns identifies the skew-symmetric matrices over two index types of
the same size. -/
noncomputable def soReindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) : LieAlgebra.Orthogonal.so ι F ≃ₗ[F] LieAlgebra.Orthogonal.so κ F where
  toFun A := ⟨Matrix.reindex e e A.1, by
    have hA : (A.1)ᵀ = -A.1 := (LieAlgebra.Orthogonal.mem_so _ _ _).1 A.2
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_reindex, hA]
    rfl⟩
  map_add' := fun A B => rfl
  map_smul' := fun c A => rfl
  invFun B := ⟨Matrix.reindex e.symm e.symm B.1, by
    have hB : (B.1)ᵀ = -B.1 := (LieAlgebra.Orthogonal.mem_so _ _ _).1 B.2
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_reindex, hB]
    rfl⟩
  left_inv A := Subtype.ext (by simp)
  right_inv B := Subtype.ext (by simp)

/-- The dimension of the skew-symmetric matrices with rows and columns in a type with `c`
elements is `c (c - 1) / 2`. -/
theorem finrank_so [CharZero F] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module.finrank F (LieAlgebra.Orthogonal.so ι F) =
      Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [(soReindex F (Fintype.equivFin ι)).finrank_eq, finrank_so_fin]

/-- The map `A ↦ A - Aᵀ`, whose kernel is the space of symmetric matrices and whose range is the
space of skew-symmetric matrices. -/
noncomputable def skewPart (ι : Type*) [Fintype ι] : Matrix ι ι F →ₗ[F] Matrix ι ι F :=
  LinearMap.id - (Matrix.transposeLinearEquiv ι ι F F).toLinearMap

variable {F}

theorem skewPart_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι F) : skewPart F ι A = A - Aᵀ :=
  rfl

/-- A matrix is in the kernel of `A ↦ A - Aᵀ` exactly when it is symmetric. -/
theorem mem_ker_skewPart {ι : Type*} [Fintype ι] (A : Matrix ι ι F) :
    A ∈ LinearMap.ker (skewPart F ι) ↔ Aᵀ = A := by
  rw [LinearMap.mem_ker, skewPart_apply, sub_eq_zero, eq_comm]

variable (F)

/-- The dimensions of the spaces of symmetric and of skew-symmetric matrices add up to the
dimension of the space of all matrices. -/
theorem finrank_ker_skewPart_add [CharZero F] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module.finrank F (LinearMap.ker (skewPart F ι)) +
      Fintype.card ι * (Fintype.card ι - 1) / 2 = Fintype.card ι * Fintype.card ι := by
  have hr : ∀ B, B ∈ LinearMap.range (skewPart F ι) ↔ B ∈ LieAlgebra.Orthogonal.so ι F := by
    intro B
    constructor
    · rintro ⟨A, rfl⟩
      rw [LieAlgebra.Orthogonal.mem_so, skewPart_apply, Matrix.transpose_sub,
        Matrix.transpose_transpose, neg_sub]
    · intro hB
      have hB' : Bᵀ = -B := (LieAlgebra.Orthogonal.mem_so _ _ _).1 hB
      refine ⟨(2 : F)⁻¹ • B, ?_⟩
      rw [skewPart_apply, Matrix.transpose_smul, hB', smul_neg, sub_neg_eq_add, ← add_smul]
      norm_num
  let e : LinearMap.range (skewPart F ι) ≃ₗ[F] LieAlgebra.Orthogonal.so ι F :=
    { toFun := fun x => ⟨x.1, (hr x.1).1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x.1, (hr x.1).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker (skewPart F ι)
  rw [e.finrank_eq, finrank_so, Module.finrank_matrix, Module.finrank_self, mul_one] at h
  omega

end LieSuperalgebraB

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Bordered minors

A matrix over a field has an invertible square block whose size is the rank. The determinants of the
larger blocks that contain it by one more row and one more column vanish. Over a ring these
determinants take arbitrary values at the deformations of the matrix.

## Main definition

* `Matrix.borderedMinor M r s i j`: the determinant of a square block, bordered by a row and a
  column.

## Main results

* `Matrix.exists_isUnit_submatrix`: the invertible block.
* `Matrix.borderedMinor_eq_zero`: the bordered minors vanish.
* `Matrix.exists_borderedMinor_eq`: the deformations.
-/

open Module

namespace Matrix

/-- A finite family of vectors has an independent subfamily that spans the same space. -/
theorem exists_linearIndependent_comp {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite ι] (f : ι → V) {a : ℕ} (h : finrank K (Submodule.span K (Set.range f)) = a) :
    ∃ r : Fin a → ι, LinearIndependent K (f ∘ r) := by
  subst h
  have := FiniteDimensional.span_of_finite K (Set.finite_range f)
  obtain ⟨g, hg, -, hg'⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range f)
  choose r hr using hg
  exact ⟨r, (funext hr : f ∘ r = g) ▸ hg'⟩

/-- A matrix over a field has an invertible square block whose size is the rank. -/
theorem exists_isUnit_submatrix {K m n : Type*} [Field K] [Finite m] [Fintype n]
    {M : Matrix m n K} {a : ℕ} (ha : M.rank = a) :
    ∃ (r : Fin a → m) (s : Fin a → n), IsUnit (M.submatrix r s) := by
  obtain ⟨r, hr⟩ := exists_linearIndependent_comp M.row (M.rank_eq_finrank_span_row.symm.trans ha)
  have hr' : (M.submatrix r id).rank = a :=
    (LinearIndependent.rank_matrix hr).trans (Fintype.card_fin a)
  obtain ⟨s, hs⟩ := exists_linearIndependent_comp (M.submatrix r id).col
    ((rank_eq_finrank_span_cols _).symm.trans hr')
  exact ⟨r, s, linearIndependent_cols_iff_isUnit.1 hs⟩

section Bordered

variable {m n A B : Type*} [CommRing A] [CommRing B] {a : ℕ} (M : Matrix m n A) (r : Fin a → m)
  (s : Fin a → n)

/-- The determinant of the block with the rows `r` and the columns `s`, bordered by the row `i` and
the column `j`. -/
def borderedMinor (i : m) (j : n) : A :=
  (M.submatrix r s).det * M i j -
    (fun l ↦ M i (s l)) ⬝ᵥ (M.submatrix r s).adjugate *ᵥ fun l ↦ M (r l) j

theorem map_borderedMinor (f : A →+* B) (i : m) (j : n) :
    f (M.borderedMinor r s i j) = (M.map f).borderedMinor r s i j := by
  have h (k l) : f ((M.submatrix r s).adjugate k l) = ((M.map f).submatrix r s).adjugate k l :=
    congr($(f.map_adjugate (M.submatrix r s)) k l)
  have h' : f (M.submatrix r s).det = ((M.map f).submatrix r s).det := f.map_det _
  simp [borderedMinor, dotProduct, mulVec, h, h']

/-- The bordered minors are zero, if a row is a combination of the rows of the block. -/
theorem borderedMinor_eq_zero_of_sum {i : m} {v : Fin a → A} (hv : ∑ l, v l • M (r l) = M i)
    (j : n) : M.borderedMinor r s i j = 0 := by
  have h₁ : (fun l ↦ M i (s l)) = v ᵥ* M.submatrix r s := by
    ext l
    rw [← hv]
    simp [vecMul, dotProduct]
  have h₂ : M i j = v ⬝ᵥ fun l ↦ M (r l) j := by
    rw [← hv]
    simp [dotProduct]
  rw [borderedMinor, h₁, h₂, ← dotProduct_mulVec, mulVec_mulVec, mul_adjugate, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, sub_self]

variable {M r s} in
/-- **Deformations with given minors.** A matrix over a quotient by a nilpotent ideal lifts with
given bordered minors of an invertible block, such that given zero columns stay zero. -/
theorem exists_borderedMinor_eq {I : Ideal A} (hI : IsNilpotent I) {M : Matrix m n (A ⧸ I)}
    (hM : IsUnit (M.submatrix r s).det) {K : Set n} (hK : ∀ i, ∀ j ∈ K, M i j = 0) {v : m → n → A}
    (hv : ∀ i ∉ Set.range r, ∀ j ∉ Set.range s, j ∉ K →
      Ideal.Quotient.mk I (v i j) = M.borderedMinor r s i j) :
    ∃ N : Matrix m n A, N.map (Ideal.Quotient.mk I) = M ∧ (∀ i, ∀ j ∈ K, N i j = 0) ∧
      ∀ i ∉ Set.range r, ∀ j ∉ Set.range s, j ∉ K → N.borderedMinor r s i j = v i j := by
  classical
  choose u hu using fun i j ↦ Ideal.Quotient.mk_surjective (M i j)
  let N₀ : Matrix m n A := .of fun i j ↦ if j ∈ K then 0 else u i j
  have h₀ : N₀.map (Ideal.Quotient.mk I) = M := by
    ext i j
    by_cases hj : j ∈ K
    · simp [N₀, hj, hK]
    · simp [N₀, hj, hu]
  obtain ⟨d, hd⟩ : IsUnit (N₀.submatrix r s).det := by
    rw [← hI.isUnit_quotient_mk_iff, RingHom.map_det]
    exact (congrArg (fun N : Matrix m n (A ⧸ I) ↦ IsUnit (N.submatrix r s).det) h₀).mpr hM
  let N : Matrix m n A := .of fun i j ↦ if i ∉ Set.range r ∧ j ∉ Set.range s ∧ j ∉ K then
    N₀ i j + ↑d⁻¹ * (v i j - N₀.borderedMinor r s i j) else N₀ i j
  have h₁ (i l) : N i (s l) = N₀ i (s l) := if_neg fun h ↦ h.2.1 ⟨l, rfl⟩
  have h₂ (l j) : N (r l) j = N₀ (r l) j := if_neg fun h ↦ h.1 ⟨l, rfl⟩
  have h₃ : N.submatrix r s = N₀.submatrix r s := ext fun i j ↦ h₁ _ _
  refine ⟨N, ?_, fun i j hj ↦ ?_, fun i hi j hj hj' ↦ ?_⟩
  · refine (ext fun i j ↦ ?_ : N.map _ = N₀.map _).trans h₀
    change Ideal.Quotient.mk I (ite _ _ _) = Ideal.Quotient.mk I (N₀ i j)
    split_ifs with h
    · rw [map_add, map_mul, map_sub, hv i h.1 j h.2.1 h.2.2, map_borderedMinor, h₀, sub_self,
        mul_zero, add_zero]
    · rfl
  · exact (if_neg fun h ↦ h.2.2 hj).trans (if_pos hj)
  · have h₄ : N i j = N₀ i j + ↑d⁻¹ * (v i j - N₀.borderedMinor r s i j) := if_pos ⟨hi, hj, hj'⟩
    have h₅ : N.borderedMinor r s i j = N₀.borderedMinor r s i j + d * (N i j - N₀ i j) := by
      simp only [borderedMinor, h₁, h₂, h₃, hd]
      ring
    rw [h₅, h₄, add_sub_cancel_left, Units.mul_inv_cancel_left, add_sub_cancel]

end Bordered

/-- The bordered minors of an invertible block of a matrix over a field vanish, if the rank is at
most the size of the block. -/
theorem borderedMinor_eq_zero {K m n : Type*} [Field K] [Finite m] [Fintype n] {M : Matrix m n K}
    {a : ℕ} {r : Fin a → m} {s : Fin a → n} (h : IsUnit (M.submatrix r s)) (ha : M.rank ≤ a)
    (i : m) (j : n) : M.borderedMinor r s i j = 0 := by
  have h₁ : LinearIndependent K (M.row ∘ r) :=
    .of_comp (LinearMap.funLeft K K s) (linearIndependent_rows_iff_isUnit.2 h)
  have h₂ : Submodule.span K (Set.range (M.row ∘ r)) = Submodule.span K (Set.range M.row) := by
    have := FiniteDimensional.span_of_finite K (Set.finite_range M.row)
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.range_comp_subset_range _ _)) ?_
    rwa [← rank_eq_finrank_span_row, finrank_span_eq_card h₁, Fintype.card_fin]
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (h₂.ge (Submodule.subset_span ⟨i, rfl⟩))
  exact M.borderedMinor_eq_zero_of_sum r s hv j

end Matrix

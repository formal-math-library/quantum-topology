import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# The form of a matrix of functions near a point

Near a point, a matrix of functions is equivalent to a block matrix with the blocks `1` and `E`,
where `E` vanishes at the point. The derivatives of `E` are those of the matrix, up to multiples of
the matrix.

## Main results

* `Matrix.exists_mul_mul_eq_smul_submatrix`: the form of a matrix near a prime ideal.
* `Matrix.mul_derivation_eq_of_mul_mul_eq_smul`: the derivatives of the second block.
-/

open Matrix

namespace Matrix

section

variable {A m : Type*} [CommRing A] [Fintype m] [DecidableEq m]

/-- Elimination without division makes a block matrix block diagonal. -/
theorem fromBlocks_mul_mul_eq_smul {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (a : Matrix p p A) (b : Matrix p q A) (c : Matrix q p A) (d : Matrix q q A) :
    fromBlocks a.adjugate 0 (-(c * a.adjugate)) (a.det • 1) * fromBlocks a b c d *
        fromBlocks 1 (-(a.adjugate * b)) 0 (a.det • 1) =
      a.det • fromBlocks 1 0 0 (a.det • d - c * a.adjugate * b) := by
  have h : a.adjugate * a = a.det • 1 := adjugate_mul a
  simp only [fromBlocks_multiply, fromBlocks_smul, Matrix.zero_mul, add_zero, Matrix.mul_zero,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, neg_add_cancel, smul_zero, zero_add, neg_zero]
  congr 2
  abel

/-- A matrix over a ring is invertible over an algebra where its determinant is. -/
theorem isUnit_map {B : Type*} [CommRing B] (f : A →+* B) {M : Matrix m m A}
    (h : IsUnit (f M.det)) : IsUnit (M.map f) :=
  (isUnit_iff_isUnit_det _).2 (by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det])

variable (P : Ideal A) [P.IsPrime]

omit [DecidableEq m] in
/-- A matrix over the residue field of a prime ideal comes from a matrix over the ring, up to a
factor. -/
theorem exists_map_residueField_eq_smul (N : Matrix m m P.ResidueField) :
    ∃ (c : P.ResidueField) (N' : Matrix m m A), c ≠ 0 ∧
      N'.map (algebraMap A P.ResidueField) = c • N := by
  obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (A ⧸ P)) fun i : m × m ↦ N i.1 i.2
  choose a ha using h
  choose N' hN' using fun i ↦ Ideal.Quotient.mk_surjective (a i)
  refine ⟨algebraMap (A ⧸ P) _ b, .of fun i j ↦ N' (i, j),
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb, ext fun i j ↦ ?_⟩
  have h := ha (i, j)
  rw [← hN'] at h
  exact h.trans (Algebra.smul_def _ _)

/-- Near a prime ideal `P`, a matrix over a commutative ring is the product of two invertible
matrices and a block matrix: one block is the identity matrix, whose size is the rank at `P`, and
the entries of the other one vanish at `P`. -/
theorem exists_mul_mul_eq_smul_submatrix (M : Matrix m m A) :
    let r := (M.map (algebraMap A P.ResidueField)).rank
    ∃ (e : m ≃ Fin r ⊕ Fin (Fintype.card m - r)) (U V : Matrix m m A) (c : A) (E : Matrix _ _ A),
      U.det ∉ P ∧ V.det ∉ P ∧ c ∉ P ∧ (∀ i j, E i j ∈ P) ∧
        U * M * V = c • (fromBlocks 1 0 0 E).submatrix e e := by
  intro r
  let f := algebraMap A P.ResidueField
  have hP (x : A) : x ∉ P ↔ f x ≠ 0 := Ideal.algebraMap_residueField_eq_zero.not.symm
  obtain ⟨U₀, V₀, e, hU₀, hV₀, h⟩ := (M.map f).exists_rank_normal_form
  obtain ⟨s, U, hs, hU⟩ := exists_map_residueField_eq_smul P U₀
  obtain ⟨t, V, ht, hV⟩ := exists_map_residueField_eq_smul P V₀
  let W := (U * M * V).submatrix e.symm e.symm
  have hW : W.map f = (t * s) • fromBlocks 1 0 0 0 := by
    have h₁ : (U * M * V).map f = (t * s) • (fromBlocks 1 0 0 0).submatrix e e := by
      rw [Matrix.map_mul, Matrix.map_mul, hU, hV, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, h]
    refine (submatrix_map f _ _ _).symm.trans ((congrArg (submatrix · e.symm e.symm) h₁).trans ?_)
    exact ext fun i j ↦ by simp
  set a := W.toBlocks₁₁
  set b := W.toBlocks₁₂
  set c := W.toBlocks₂₁
  set d := W.toBlocks₂₂
  have ha : a.det ∉ P := by
    rw [hP, RingHom.map_det]
    have h₁ : a.map f = (t * s) • 1 := by
      refine (congrArg toBlocks₁₁ hW).trans ?_
      rw [fromBlocks_smul, toBlocks_fromBlocks₁₁]
    refine (congrArg det h₁).trans_ne ?_
    rw [det_smul, det_one, mul_one]
    exact pow_ne_zero _ (mul_ne_zero ht hs)
  have hU₁ : U.det ∉ P := by
    rw [hP, RingHom.map_det]
    refine (congrArg det hU).trans_ne ?_
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs) ((isUnit_iff_isUnit_det _).1 hU₀).ne_zero
  have hV₁ : V.det ∉ P := by
    rw [hP, RingHom.map_det]
    refine (congrArg det hV).trans_ne ?_
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht) ((isUnit_iff_isUnit_det _).1 hV₀).ne_zero
  have hm {x y : A} (hx : x ∉ P) (hy : y ∉ P) : x * y ∉ P := Ideal.IsPrime.mul_notMem ‹_› hx hy
  have hn {x : A} (hx : x ∉ P) (n : ℕ) : x ^ n ∉ P :=
    fun h ↦ hx (Ideal.IsPrime.mem_of_pow_mem ‹_› n h)
  have h₁ := fromBlocks_mul_mul_eq_smul a b c d
  set L : Matrix (Fin r ⊕ Fin (Fintype.card m - r)) (Fin r ⊕ Fin (Fintype.card m - r)) A :=
    fromBlocks a.adjugate 0 (-(c * a.adjugate)) (a.det • 1)
  set R : Matrix (Fin r ⊕ Fin (Fintype.card m - r)) (Fin r ⊕ Fin (Fintype.card m - r)) A :=
    fromBlocks 1 (-(a.adjugate * b)) 0 (a.det • 1)
  rw [fromBlocks_toBlocks] at h₁
  refine ⟨e, L.submatrix e e * U, V * R.submatrix e e, a.det,
    a.det • d - c * a.adjugate * b, ?_, ?_, ha, fun i j ↦ ?_, ?_⟩
  · rw [det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_adjugate, det_smul, det_one,
      mul_one]
    exact hm (hm (hn ha _) (hn ha _)) hU₁
  · rw [det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_smul, det_one, det_one,
      mul_one, one_mul]
    exact hm hV₁ (hn ha _)
  · have h₂ (k l) (h : (f (W k l)) = 0) : W k l ∈ P := Ideal.algebraMap_residueField_eq_zero.1 h
    have h₃ (k) : W k (.inr j) ∈ P := h₂ _ _ (congr($hW k (.inr j)).trans (by cases k <;> simp))
    refine sub_mem (P.mul_mem_left _ (h₃ (.inr i))) ?_
    rw [Matrix.mul_apply]
    exact P.sum_mem fun k _ ↦ P.mul_mem_left _ (h₃ (.inl k))
  · have h₂ : U * M * V = W.submatrix e e := by simp [W]
    calc
      _ = L.submatrix e e * (U * M * V) * R.submatrix e e := by simp only [Matrix.mul_assoc]
      _ = (L * W * R).submatrix e e := by rw [h₂, submatrix_mul_equiv, submatrix_mul_equiv]
      _ = _ := congrArg (submatrix · e e) h₁

end

variable {F A κ : Type*} [CommRing F] [CommRing A] [Algebra F A] [CommRing κ] [Algebra F κ]
  [Algebra A κ] {m n l p q : Type*}

/-- The product rule for the entries of matrices. -/
theorem map_derivation_mul [Fintype n] (d : Derivation F A κ) (M : Matrix m n A)
    (N : Matrix n l A) : (M * N).map d =
      M.map (algebraMap A κ) * N.map d + M.map d * N.map (algebraMap A κ) := by
  refine ext fun i j ↦ ?_
  simp only [map_apply, mul_apply, add_apply, map_sum, Derivation.leibniz, Algebra.smul_def,
    Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Let a matrix `M` be equivalent to a block matrix with the blocks `1` and `E`, where `E` vanishes
after a base change. If the derivative of `M` there is `N`, up to multiples of `M`, then the
derivative of `E` is a block of `N`, up to the equivalence. -/
theorem mul_derivation_eq_of_mul_mul_eq_smul [Fintype m] [DecidableEq m] [DecidableEq p]
    (d : Derivation F A κ) {M U V : Matrix m m A} {c : A} {E : Matrix q q A} {e : m ≃ p ⊕ q}
    (h : U * M * V = c • (fromBlocks 1 0 0 E).submatrix e e)
    (hE : ∀ i j, algebraMap A κ (E i j) = 0) (hU : IsUnit (U.map (algebraMap A κ)))
    (hV : IsUnit (V.map (algebraMap A κ))) {N X Y : Matrix m m κ}
    (hN : M.map d = N + X * M.map (algebraMap A κ) + M.map (algebraMap A κ) * Y) (i j : q) :
    algebraMap A κ c * d (E i j) = (U.map (algebraMap A κ) * N * V.map (algebraMap A κ))
      (e.symm (.inr i)) (e.symm (.inr j)) := by
  set f := algebraMap A κ
  obtain ⟨U', hU'⟩ := hU
  obtain ⟨V', hV'⟩ := hV
  have h₁ : U'.1 * M.map f * V'.1 = f c • (fromBlocks 1 0 0 0).submatrix e e := by
    rw [hU', hV', ← Matrix.map_mul, ← Matrix.map_mul, h]
    refine ext fun a b ↦ (map_mul f c _).trans (congrArg (f c * ·) ?_)
    obtain ⟨a, rfl⟩ := e.symm.surjective a
    obtain ⟨b, rfl⟩ := e.symm.surjective b
    cases a <;> cases b <;> simp [hE, one_apply, apply_ite f]
  have h₂ (Z : Matrix m m κ) (a) : (Z * (M.map f * V'.1)) a (e.symm (.inr j)) = 0 := by
    have h₃ : Z * (M.map f * V'.1) = Z * U'⁻¹.1 * (f c • (fromBlocks 1 0 0 0).submatrix e e) := by
      rw [← h₁, Matrix.mul_assoc Z, Matrix.mul_assoc U'.1, Units.inv_mul_cancel_left]
    rw [h₃]
    refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
    obtain ⟨b, rfl⟩ := e.symm.surjective b
    cases b <;> simp
  have h₃ (Z : Matrix m m κ) (a) : (U'.1 * M.map f * Z) (e.symm (.inr i)) a = 0 := by
    have h₃ : U'.1 * M.map f * Z = f c • (fromBlocks 1 0 0 0).submatrix e e * (V'⁻¹.1 * Z) := by
      rw [← h₁, Matrix.mul_assoc _ V'.1, Units.mul_inv_cancel_left]
    rw [h₃]
    refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_left ?_ _
    obtain ⟨b, rfl⟩ := e.symm.surjective b
    cases b <;> simp
  have h₄ : f c * d (E i j) = (U * M * V).map d (e.symm (.inr i)) (e.symm (.inr j)) := by
    have h₅ : (U * M * V) (e.symm (.inr i)) (e.symm (.inr j)) = c * E i j := by simp [h]
    rw [map_apply, h₅, d.leibniz, Algebra.smul_def, Algebra.smul_def, hE, zero_mul, add_zero]
  rw [h₄, map_derivation_mul, map_derivation_mul, hN, ← hU', ← hV', Matrix.map_mul, ← hU']
  have h₅ : U'.1 * M.map f * V.map d + (U'.1 * (N + X * M.map f + M.map f * Y) +
      U.map d * M.map f) * V'.1 = U'.1 * N * V'.1 + (U'.1 * X + U.map d) * (M.map f * V'.1) +
        U'.1 * M.map f * (V.map d + Y * V'.1) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [h₅, add_apply, add_apply, h₂, h₃, add_zero, add_zero]

end Matrix

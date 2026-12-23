import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.IntegerRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices congruent to the unit matrix

Let `O` be the ring of integers of an extension `E` of `ℚ_ℓ`. The matrices with coefficients in `O`
that are the unit matrix modulo the maximal ideal form a group, the principal congruence subgroup.

## Main definitions

* `integerIdeal`: the maximal ideal of `O`.
* `IsCongruent`: the matrices that are congruent to the unit matrix.
-/

open Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))

/-- The maximal ideal of the ring of integers. -/
def integerIdeal : Ideal (integerRing ℓ E) where
  carrier := {x | ‖(x : PadicAlgCl ℓ)‖ < 1}
  add_mem' {x y} hx hy :=
    (IsUltrametricDist.norm_add_le_max (x : PadicAlgCl ℓ) y).trans_lt (max_lt hx hy)
  zero_mem' := norm_zero.trans_lt zero_lt_one
  smul_mem' c x hx := by
    change ‖(c * x : PadicAlgCl ℓ)‖ < 1
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2.2 (norm_nonneg _) hx

variable {E} {I : Type*} [Fintype I] [DecidableEq I]

/-- Ring homomorphisms between fields commute with inverses of matrices. -/
theorem map_inv_matrix {K L : Type*} [Field K] [Field L] (φ : L →+* K) (N : Matrix I I L) :
    (N.map φ)⁻¹ = N⁻¹.map φ := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, inv_def, inv_def, ← RingHom.map_det,
    ← RingHom.map_adjugate, Ring.inverse_eq_inv', Ring.inverse_eq_inv', ← map_inv₀]
  exact (Matrix.map_smul' φ _ _ (map_mul φ)).symm

/-- The inverse of a matrix has its coefficients in every field that contains those of the
matrix. -/
theorem inv_apply_mem {M : Matrix I I (PadicAlgCl ℓ)} (h : ∀ i j, M i j ∈ E) (i j : I) :
    M⁻¹ i j ∈ E := by
  let N : Matrix I I E := .of fun i j ↦ ⟨M i j, h i j⟩
  have h₁ : M = N.map (E.val : E →+* PadicAlgCl ℓ) := rfl
  rw [h₁, map_inv_matrix]
  exact (N⁻¹ i j).2

variable (E) in
/-- A matrix is congruent to the unit matrix if the coefficients of the difference belong to the
maximal ideal of the ring of integers. -/
def IsCongruent (M : Matrix I I (PadicAlgCl ℓ)) : Prop :=
  ∃ N : Matrix I I (integerRing ℓ E), N.map (integerRing ℓ E).subtype = M ∧
    N.map (Ideal.Quotient.mk (integerIdeal E)) = 1

/-- The product of two matrices congruent to the unit matrix. -/
theorem IsCongruent.mul {M N : Matrix I I (PadicAlgCl ℓ)} (hM : IsCongruent E M)
    (hN : IsCongruent E N) : IsCongruent E (M * N) := by
  obtain ⟨M, rfl, hM⟩ := hM
  obtain ⟨N, rfl, hN⟩ := hN
  exact ⟨M * N, by rw [Matrix.map_mul], by rw [Matrix.map_mul, hM, hN, mul_one]⟩

/-- The elements `1 + x` with `x` in the maximal ideal are units. -/
theorem isUnit_of_sub_mem {x : integerRing ℓ E} (hx : x - 1 ∈ integerIdeal E) : IsUnit x := by
  refine isUnit_integerRing ?_
  have hx : ‖x.1 - 1‖ < 1 := hx
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x.1 - 1) (y := 1)
    (by simpa using hx.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right hx.le] at h

/-- The determinant of a matrix congruent to the unit matrix is a unit. -/
theorem isUnit_det_of_map_eq_one {M : Matrix I I (integerRing ℓ E)}
    (hM : M.map (Ideal.Quotient.mk (integerIdeal E)) = 1) : IsUnit M.det :=
  isUnit_of_sub_mem (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, det_one, map_one]))

/-- Matrices congruent to the unit matrix are invertible. -/
theorem IsCongruent.isUnit_det {M : Matrix I I (PadicAlgCl ℓ)} (hM : IsCongruent E M) :
    IsUnit M.det := by
  obtain ⟨M, rfl, hM⟩ := hM
  have := (isUnit_det_of_map_eq_one hM).map (integerRing ℓ E).subtype
  rwa [RingHom.map_det] at this

/-- The inverse of a matrix congruent to the unit matrix. -/
theorem IsCongruent.inv {M : Matrix I I (PadicAlgCl ℓ)} (hM : IsCongruent E M) :
    IsCongruent E M⁻¹ := by
  obtain ⟨M, rfl, hM⟩ := hM
  have h := isUnit_det_of_map_eq_one hM
  refine ⟨M⁻¹, (inv_eq_left_inv ?_).symm, ?_⟩
  · rw [← Matrix.map_mul, nonsing_inv_mul _ h]
    simp
  · have h := congrArg (fun N ↦ N.map (Ideal.Quotient.mk (integerIdeal E))) (nonsing_inv_mul M h)
    rw [Matrix.map_mul, hM, mul_one] at h
    simpa using h

/-- Matrices congruent to the unit matrix preserve integral vectors and their classes modulo the
maximal ideal. -/
theorem IsCongruent.vecMul_sub_mem {M : Matrix I I (PadicAlgCl ℓ)} (hM : IsCongruent E M)
    (v : I → integerRing ℓ E) : ∃ w : I → integerRing ℓ E, (∀ i, w i - v i ∈ integerIdeal E) ∧
      ∀ i, Matrix.vecMul (fun i ↦ (v i).1) M i = w i := by
  obtain ⟨M, rfl, hM⟩ := hM
  refine ⟨Matrix.vecMul v M, fun i ↦ Ideal.Quotient.eq.1 ?_, fun i ↦
    ((integerRing ℓ E).subtype.map_vecMul M v i).symm⟩
  rw [RingHom.map_vecMul, hM, vecMul_one]
  rfl

omit [Fintype I] in
/-- A matrix is congruent to the unit matrix if and only if its coefficients belong to `E` and the
coefficients of the difference have norm less than `1`. -/
theorem isCongruent_iff {M : Matrix I I (PadicAlgCl ℓ)} : IsCongruent E M ↔
    ∀ i j, M i j ∈ E ∧ ‖M i j - (1 : Matrix I I (PadicAlgCl ℓ)) i j‖ < 1 := by
  have h₁ (i j : I) : ((1 : Matrix I I (integerRing ℓ E)) i j : PadicAlgCl ℓ) =
      (1 : Matrix I I (PadicAlgCl ℓ)) i j := by
    rw [one_apply, one_apply]
    split_ifs <;> rfl
  have h₂ (N : Matrix I I (integerRing ℓ E)) : N.map (Ideal.Quotient.mk (integerIdeal E)) = 1 ↔
      ∀ i j, ‖(N i j : PadicAlgCl ℓ) - (1 : Matrix I I (PadicAlgCl ℓ)) i j‖ < 1 := by
    rw [← Matrix.map_one (Ideal.Quotient.mk (integerIdeal E)) (map_zero _) (map_one _),
      ← Matrix.ext_iff]
    refine forall₂_congr fun i j ↦ Ideal.Quotient.eq.trans ?_
    rw [← h₁]
    rfl
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨N, rfl, hN⟩ i j
    exact ⟨(N i j).2.1, (h₂ N).1 hN i j⟩
  · have h₃ (i j : I) : M i j ∈ integerRing ℓ E := by
      refine ⟨(h i j).1, ?_⟩
      have := IsUltrametricDist.norm_add_le_max (M i j - (1 : Matrix I I _) i j)
        ((1 : Matrix I I _) i j)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (h i j).2.le (h₁ i j ▸ ((1 : Matrix I I (integerRing ℓ E)) i j).2.2))
    exact ⟨.of fun i j ↦ ⟨M i j, h₃ i j⟩, rfl, (h₂ _).2 fun i j ↦ (h i j).2⟩

end ComparisonTheorems.GeometricCanonicalBasis

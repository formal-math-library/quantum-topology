/-
Neumann–Zagier matrices as the upper half of a symplectic matrix.
-/
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Neumann–Zagier matrices and the symplectic group

Two square matrices `A` and `B` over a field are the upper half of a symplectic matrix exactly when
`A Bᵀ` is symmetric and the rows of `(A B)` are independent.  Then `A P + B Q = 1` for some `P` and
`Q`, and the lower half can be taken to be `(-Qᵀ - Pᵀ Q A, Pᵀ - Pᵀ Q B)`.

## Main results

* `Matrix.exists_fromBlocks_mem_symplecticGroup_iff`: the criterion.
* `TuraevViro.IsAttachedToTriangulation.exists_fromBlocks_mem_symplecticGroup`: the matrices read
  off from a one-cusped triangulation are the upper half of a symplectic matrix.
-/

open Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix is symplectic exactly when its upper half `(A B)` and its lower half `(C D)` have
`A Bᵀ` and `C Dᵀ` symmetric and `A Dᵀ - B Cᵀ = 1`. -/
theorem fromBlocks_mem_symplecticGroup_iff_rows {R : Type*} [CommRing R] {A B C D : Matrix ι ι R} :
    fromBlocks A B C D ∈ symplecticGroup ι R ↔
      A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  rw [← SymplecticGroup.transpose_mem_iff, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_transpose]

/-- **Two square matrices are the upper half of a symplectic matrix** exactly when `A Bᵀ` is
symmetric and the rows of `(A B)` are independent. -/
theorem exists_fromBlocks_mem_symplecticGroup_iff {K : Type*} [Field K] {A B : Matrix ι ι K} :
    (∃ C D : Matrix ι ι K, fromBlocks A B C D ∈ symplecticGroup ι K) ↔
      A * Bᵀ = B * Aᵀ ∧ ∀ v : ι → K, v ᵥ* A = 0 → v ᵥ* B = 0 → v = 0 := by
  constructor
  · rintro ⟨C, D, h⟩
    obtain ⟨hs, -, h1⟩ := fromBlocks_mem_symplecticGroup_iff_rows.1 h
    refine ⟨hs, fun v hA hB => ?_⟩
    rw [← vecMul_one v, ← h1, vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul, hA, hB, zero_vecMul,
      zero_vecMul, sub_zero]
  · rintro ⟨hs, hr⟩
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (vecMulLinear (fromCols A B))
      ((LinearMap.ker_eq_bot').2 fun v hv => by
        rw [vecMulLinear_apply, vecMul_fromCols] at hv
        exact hr v (funext fun i => congrFun hv (.inl i)) (funext fun i => congrFun hv (.inr i)))
    let N : Matrix (ι ⊕ ι) ι K := toLinearMapRight'.symm g
    have hN : A * N.toRows₁ + B * N.toRows₂ = 1 := by
      rw [← fromCols_mul_fromRows, fromRows_toRows]
      apply toLinearMapRight'.injective
      rw [toLinearMapRight'_mul, toLinearMapRight'_one, LinearEquiv.apply_symm_apply]
      exact hg
    set P := N.toRows₁
    set Q := N.toRows₂
    have hN' : Pᵀ * Aᵀ + Qᵀ * Bᵀ = 1 := by
      rw [← transpose_mul, ← transpose_mul, ← transpose_add, hN, transpose_one]
    refine ⟨-Qᵀ - Pᵀ * Q * A, Pᵀ - Pᵀ * Q * B, fromBlocks_mem_symplecticGroup_iff_rows.2
      ⟨hs, ?_, ?_⟩⟩
    · simp only [transpose_sub, transpose_neg, transpose_mul, transpose_transpose]
      refine sub_eq_zero.1 (Eq.trans (b := (Pᵀ * Aᵀ + Qᵀ * Bᵀ - 1) * (Qᵀ * P) -
        Pᵀ * Q * (A * P + B * Q - 1) + Pᵀ * Q * (A * Bᵀ - B * Aᵀ) * (Qᵀ * P)) (by noncomm_ring) ?_)
      rw [hN, hN', hs]
      simp
    · simp only [transpose_sub, transpose_neg, transpose_mul, transpose_transpose]
      refine Eq.trans (b := A * P + B * Q - (A * Bᵀ - B * Aᵀ) * (Qᵀ * P)) (by noncomm_ring) ?_
      rw [hN, hs]
      simp

end Matrix

namespace TuraevViro

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℤ} {ν : ι → ℤ}

/-- **The matrices read off from a one-cusped triangulation are the upper half of a symplectic
matrix**, with a lower half that has rational entries. -/
theorem IsAttachedToTriangulation.exists_fromBlocks_mem_symplecticGroup
    (h : IsAttachedToTriangulation A B ν) :
    ∃ C D : Matrix ι ι ℚ,
      fromBlocks (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) C D ∈
        symplecticGroup ι ℚ := by
  refine Matrix.exists_fromBlocks_mem_symplecticGroup_iff.2 ⟨?_, fun v hA hB => ?_⟩
  · rw [← transpose_map, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h.mul_transpose_eq]
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    choose w hw using hb
    have hwv : Int.castRingHom ℚ ∘ w = ((b : ℤ) : ℚ) • v := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← zsmul_eq_mul]
      exact hw i
    have key : ∀ M : Matrix ι ι ℤ, v ᵥ* M.map (Int.castRingHom ℚ) = 0 → w ᵥ* M = 0 := fun M hM =>
      funext fun j => (Int.castRingHom ℚ).injective_int <| by
        rw [RingHom.map_vecMul, hwv, smul_vecMul, hM, smul_zero, Pi.zero_apply, Pi.zero_apply,
          map_zero]
    have h0 := h.eq_zero_of_vecMul_eq_zero (key A hA) (key B hB)
    rw [h0] at hwv
    refine (smul_eq_zero.1 (hwv.symm.trans (funext fun _ => map_zero _))).resolve_left ?_
    exact Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)

end TuraevViro

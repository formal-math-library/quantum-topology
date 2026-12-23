/-
The determinant `det (V - t Vᵀ)` under S-equivalence.
-/
import Canon.Knot.SeifertAlexander
import Canon.LinearAlgebra.Matrix.SEquivalence
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# The Alexander polynomial of a Seifert matrix under S-equivalence

A unimodular congruence multiplies `det (V - t Vᵀ)` by `1` and each enlargement by `t`.

## Main results

* `Matrix.IsSEquivalent.exists_seifertAlexander_eq`: S-equivalent matrices have polynomials that
  differ by a power of `t`.
-/

open LaurentPolynomial

namespace Matrix

/-- A block matrix whose corner is antidiagonal with unit entries and whose borders meet only the
first new coordinate has the determinant of its block times that of the corner. -/
theorem det_fromBlocks_antidiagonal {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) {b c : R} (hb : IsUnit b) (hc : IsUnit c) :
    (fromBlocks A (of fun i j => ![u i, 0] j) (of fun i j => ![v j, 0] i) !![0, b; c, 0]).det =
      -(b * c) * A.det := by
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  let _ : Invertible (!![0, (b : R); (c : R), 0]) :=
    ⟨!![0, ((c⁻¹ : Rˣ) : R); ((b⁻¹ : Rˣ) : R), 0],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]⟩
  rw [det_fromBlocks₂₂]
  have h : (of fun i j => ![u i, 0] j : Matrix (Fin n) (Fin 2) R) *
      ⅟(!![0, (b : R); (c : R), 0]) *
        (of fun i j => ![v j, 0] i : Matrix (Fin 2) (Fin n) R) = 0 := by
    ext i j
    change (_ * !![0, ((c⁻¹ : Rˣ) : R); ((b⁻¹ : Rˣ) : R), 0] * _ : Matrix (Fin n) (Fin n) R) i j = 0
    simp [mul_apply, Fin.sum_univ_two]
  rw [h, sub_zero, det_fin_two]
  simp

/-- A congruence commutes with forming `A - t B`. -/
theorem congr_sub_smul {R : Type*} [CommRing R] {n : ℕ} (A B Q : Matrix (Fin n) (Fin n) R) (t : R) :
    Qᵀ * A * Q - t • (Qᵀ * B * Q) = Qᵀ * (A - t • B) * Q := by
  simp [Matrix.mul_sub, Matrix.sub_mul]

/-- A move of S-equivalence multiplies `det (V - t Vᵀ)` by a power of `t`. -/
theorem IsSEquivalent.Move.exists_seifertAlexander_eq {a b : Σ n, Matrix (Fin n) (Fin n) ℤ}
    (hab : IsSEquivalent.Move a b) :
    ∃ k : ℤ, seifertAlexander b.2 = T k * seifertAlexander a.2 := by
  cases hab with
  | congr V P hP =>
    refine ⟨0, ?_⟩
    have hmap : ∀ W : Matrix _ _ ℤ, (Pᵀ * W * P).map (C : ℤ → ℤ[T;T⁻¹]) =
        Pᵀ.map C * W.map C * P.map C := fun W => by
      rw [Matrix.map_mul, Matrix.map_mul]
    have ht : (Pᵀ * V * P)ᵀ = Pᵀ * Vᵀ * P := by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have hsq : (P.map (C : ℤ → ℤ[T;T⁻¹])).det * (P.map (C : ℤ → ℤ[T;T⁻¹])).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul,
        Int.isUnit_mul_self hP, map_one]
    show seifertAlexander (Pᵀ * V * P) = T 0 * seifertAlexander V
    rw [seifertAlexander, seifertAlexander, ht, hmap, hmap, T_zero, one_mul,
      show Pᵀ.map (C : ℤ → ℤ[T;T⁻¹]) = (P.map C)ᵀ from transpose_map, congr_sub_smul,
      det_mul, det_mul, det_transpose]
    linear_combination (V.map (C : ℤ → ℤ[T;T⁻¹]) -
      (T 1 : ℤ[T;T⁻¹]) • Vᵀ.map C).det * hsq
  | @column n V ξ =>
    refine ⟨1, ?_⟩
    show seifertAlexander ((fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) = T 1 * seifertAlexander V
    have h : ((fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).map
        (C : ℤ → ℤ[T;T⁻¹]) - (T 1 : ℤ[T;T⁻¹]) •
          (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0])ᵀ.map C) =
        fromBlocks (V.map C - (T 1 : ℤ[T;T⁻¹]) • Vᵀ.map C)
          (of fun i j => ![C (ξ i), 0] j) (of fun i j => ![-(T 1 * C (ξ j)), 0] i)
          !![0, 1; -(T 1), 0] := by
      ext (i | i) (j | j) : 2
      · simp
      · fin_cases j <;> simp
      · fin_cases i <;> simp
      · fin_cases i <;> fin_cases j <;> simp
    rw [seifertAlexander, seifertAlexander]
    change (((fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).map (C : ℤ → ℤ[T;T⁻¹]) -
      (T 1 : ℤ[T;T⁻¹]) •
      (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0])ᵀ.map C).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).det = _
    rw [det_submatrix_equiv_self, h,
      det_fromBlocks_antidiagonal _ _ _ isUnit_one (isUnit_T (R := ℤ) 1).neg]
    ring
  | @row n V ξ =>
    refine ⟨1, ?_⟩
    show seifertAlexander ((fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) = T 1 * seifertAlexander V
    have h : ((fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).map
        (C : ℤ → ℤ[T;T⁻¹]) - (T 1 : ℤ[T;T⁻¹]) •
          (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0])ᵀ.map C) =
        fromBlocks (V.map C - (T 1 : ℤ[T;T⁻¹]) • Vᵀ.map C)
          (of fun i j => ![-(T 1 * C (ξ i)), 0] j) (of fun i j => ![C (ξ j), 0] i)
          !![0, -(T 1); 1, 0] := by
      ext (i | i) (j | j) : 2
      · simp
      · fin_cases j <;> simp
      · fin_cases i <;> simp
      · fin_cases i <;> fin_cases j <;> simp
    rw [seifertAlexander, seifertAlexander]
    change (((fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).map (C : ℤ → ℤ[T;T⁻¹]) -
      (T 1 : ℤ[T;T⁻¹]) •
      (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0])ᵀ.map C).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).det = _
    rw [det_submatrix_equiv_self, h,
      det_fromBlocks_antidiagonal _ _ _ (isUnit_T (R := ℤ) 1).neg isUnit_one]
    ring

/-- **S-equivalent matrices have Alexander polynomials that differ by a power of `t`.** -/
theorem IsSEquivalent.exists_seifertAlexander_eq {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}
    {W : Matrix (Fin m) (Fin m) ℤ} (hVW : V.IsSEquivalent W) :
    ∃ k : ℤ, seifertAlexander W = T k * seifertAlexander V := by
  suffices ∀ a b : Σ n, Matrix (Fin n) (Fin n) ℤ, Relation.EqvGen IsSEquivalent.Move a b →
      ∃ k : ℤ, seifertAlexander b.2 = T k * seifertAlexander a.2 from this ⟨n, V⟩ ⟨m, W⟩ hVW
  intro a b hab
  induction hab with
  | rel a b hm => exact hm.exists_seifertAlexander_eq
  | refl a => exact ⟨0, by rw [T_zero, one_mul]⟩
  | symm a b _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨-k, by rw [hk, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    exact ⟨l + k, by rw [hl, hk, ← mul_assoc, ← T_add]⟩

end Matrix

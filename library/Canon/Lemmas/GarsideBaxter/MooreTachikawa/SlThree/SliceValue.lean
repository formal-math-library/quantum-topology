/-
The points of the trinion of `SL₃` over the slice of one moment map.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CyclicFrame
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-!
# The chart of the trinion over the slice

A point of the trinion has three moment matrices and two tensors, each seen as the three matrices
of its values of the last index.  When the third moment matrix is `!![0, p, q; 1, 0, p; 0, 1, 0]`,
the identities of the trinion determine the point from the last matrix `γ` of the first tensor
and the transpose `N` of the second moment matrix, with `det γ = 1` and `tr N = 0`.  Where the first
vector is cyclic for `N` and the cubic has three roots, `N` is conjugate by a matrix of
determinant one to the diagonal matrix of the roots; these `N` are dense along lines.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.sliceMoment γ N`,
  `GarsideBaxter.MooreTachikawa.SlThree.sliceTensor γ N`,
  `GarsideBaxter.MooreTachikawa.SlThree.sliceDual γ N`: the point with coordinates `γ` and `N`.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_sliceValue`: every point over the slice is one.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_cyclicConjugate`: a matrix with a cyclic vector
  is conjugate to a slice matrix.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_cyclicLine`: the cyclic ones with three roots are
  dense along lines.
-/

noncomputable section

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The slice matrix with parameters `p` and `q`. -/
def sliceMatrix (p q : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, p, q; 1, 0, p; 0, 1, 0]

/-- The first parameter of the slice at a traceless matrix. -/
def sliceParam (N : Matrix (Fin 3) (Fin 3) R) : R :=
  (1 / 4 : ℂ) • (N * N).trace

/-- The moment matrices of the slice point. -/
def sliceMoment (γ N : Matrix (Fin 3) (Fin 3) R) : Fin 3 → Matrix (Fin 3) (Fin 3) R :=
  ![γ * N * γ.adjugate, Nᵀ, sliceMatrix (sliceParam N) N.det]

/-- The first tensor of the slice point, by the values of its last index. -/
def sliceTensor (γ N : Matrix (Fin 3) (Fin 3) R) : Fin 3 → Matrix (Fin 3) (Fin 3) R :=
  ![γ * (N * N - sliceParam N • 1), γ * N, γ]

/-- The second tensor of the slice point, by the values of its last index. -/
def sliceDual (γ N : Matrix (Fin 3) (Fin 3) R) : Fin 3 → Matrix (Fin 3) (Fin 3) R :=
  ![-γ.adjugateᵀ, -(γ.adjugateᵀ * Nᵀ), -(γ.adjugateᵀ * (Nᵀ * Nᵀ - sliceParam N • 1))]

section Map

variable (f : R →ₐ[ℂ] S) (γ N : Matrix (Fin 3) (Fin 3) R)

/-- The first parameter commutes with maps. -/
theorem map_sliceParam : f (sliceParam N) = sliceParam (N.map f) := by
  simp [sliceParam, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

/-- The moment matrices commute with maps. -/
theorem map_sliceMoment (r : Fin 3) :
    (sliceMoment γ N r).map f = sliceMoment (γ.map f) (N.map f) r := by
  fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sliceMoment, sliceMatrix, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mul_apply, Fin.sum_univ_three, map_sliceParam]

/-- The first tensor commutes with maps. -/
theorem map_sliceTensor (k : Fin 3) :
    (sliceTensor γ N k).map f = sliceTensor (γ.map f) (N.map f) k := by
  change f.mapMatrix _ = sliceTensor (f.mapMatrix γ) (f.mapMatrix N) k
  have h : f.mapMatrix (sliceParam N • (1 : Matrix (Fin 3) (Fin 3) R)) =
      sliceParam (f.mapMatrix N) • 1 := by
    rw [AlgHom.mapMatrix_apply, Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero f),
      Matrix.smul_one_eq_diagonal]
    simp [map_sliceParam]
  revert k
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, sliceTensor, Matrix.cons_val_zero,
    Matrix.cons_val_succ, map_mul, map_sub, h, and_self]

/-- The second tensor commutes with maps. -/
theorem map_sliceDual (k : Fin 3) :
    (sliceDual γ N k).map f = sliceDual (γ.map f) (N.map f) k := by
  change f.mapMatrix _ = sliceDual (f.mapMatrix γ) (f.mapMatrix N) k
  have h : f.mapMatrix (sliceParam N • (1 : Matrix (Fin 3) (Fin 3) R)) =
      sliceParam (f.mapMatrix N) • 1 := by
    rw [AlgHom.mapMatrix_apply, Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero f),
      Matrix.smul_one_eq_diagonal]
    simp [map_sliceParam]
  have hT : ∀ M : Matrix (Fin 3) (Fin 3) R, f.mapMatrix Mᵀ = (f.mapMatrix M)ᵀ := fun _ ↦ rfl
  revert k
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, sliceDual, Matrix.cons_val_zero,
    Matrix.cons_val_succ, map_neg, map_mul, map_sub, h, hT, f.map_adjugate, and_self]

end Map

/-- Whether the first vector is cyclic, as a determinant, commutes with maps. -/
theorem map_det_cyclicFrame (f : R →ₐ[ℂ] S) (N : Matrix (Fin 3) (Fin 3) R) :
    f (cyclicFrame N (Pi.single 0 1)).det = (cyclicFrame (N.map f) (Pi.single 0 1)).det := by
  change (f : R →+* S) _ = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, cyclicFrame_map]
  congr 2
  funext i
  fin_cases i <;> simp

/-- A traceless matrix with a cyclic vector is conjugate to a slice matrix. -/
theorem exists_cyclicConjugate {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.trace = 0) {v : Fin 3 → ℂ}
    (h : (cyclicFrame N v).det ≠ 0) : ∃ k : Matrix (Fin 3) (Fin 3) ℂ, k.det = 1 ∧
      N * k = k * sliceMatrix (sliceParam N) N.det := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (cyclicFrame N v).det⁻¹ (n := 3) (by norm_num)
  let U : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, -sliceParam N; 0, 1, 0; 0, 0, 1]
  refine ⟨c • (cyclicFrame N v * U), ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, hc, Matrix.det_mul,
      show U.det = 1 by simp [U, Matrix.det_fin_three], mul_one]
    exact inv_mul_cancel₀ h
  · have h22 : N 2 2 = -(N 0 0 + N 1 1) := by
      rw [Matrix.trace_fin_three] at hN
      linear_combination hN
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, cyclicFrame, sliceMatrix, sliceParam, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.trace_fin_three, Matrix.det_fin_three, h22, -mulVec_mulVec] <;>
      ring

/-- The discriminant of the cubic `x ^ 3 - 2 p x - q` at a matrix. -/
def rootDiscr (N : Matrix (Fin 3) (Fin 3) R) : R :=
  (32 : ℂ) • sliceParam N ^ 3 - (27 : ℂ) • N.det ^ 2

/-- The discriminant commutes with maps. -/
theorem map_rootDiscr (f : R →ₐ[ℂ] S) (N : Matrix (Fin 3) (Fin 3) R) :
    f (rootDiscr N) = rootDiscr (N.map f) := by
  simp [rootDiscr, Matrix.det_fin_three, map_sliceParam]

/-- Cyclic matrices with three roots are dense on a line through any traceless matrix. -/
theorem exists_cyclicLine {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.trace = 0) :
    ∃ L : Matrix (Fin 3) (Fin 3) (Polynomial ℂ), L.trace = 0 ∧
      L.map (Polynomial.aeval (1 : ℂ)) = N ∧
      {t : ℂ | (cyclicFrame (L.map (Polynomial.aeval t)) (Pi.single 0 1)).det ≠ 0 ∧
        rootDiscr (L.map (Polynomial.aeval t)) ≠ 0}.Infinite := by
  let N₀ : Matrix (Fin 3) (Fin 3) ℂ := sliceMatrix 0 1
  let L : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    Matrix.of fun i j ↦ Polynomial.C (N₀ i j) + Polynomial.C (N i j - N₀ i j) * Polynomial.X
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [Matrix.trace_fin_three] at hN ⊢
    simp [L, N₀, sliceMatrix]
    rw [← add_mul, ← add_mul, ← map_add, ← map_add, hN, map_zero, zero_mul]
  · ext i j
    simp [L]
  · have hL : L.map (Polynomial.aeval (0 : ℂ)) = N₀ := by ext i j; simp [L]
    have hD : (cyclicFrame L (Pi.single 0 1)).det * rootDiscr L ≠ 0 := fun hz ↦ by
      have h0 := congrArg (Polynomial.aeval (0 : ℂ)) hz
      rw [map_mul, map_zero, map_det_cyclicFrame, map_rootDiscr, hL] at h0
      simp [cyclicFrame, dotProduct, rootDiscr, N₀, sliceMatrix, sliceParam,
        Matrix.det_fin_three, Fin.sum_univ_three, Matrix.trace_fin_three] at h0
    refine ((Polynomial.finite_setOfPred_isRoot hD).infinite_compl).mono fun t ht ↦ ?_
    refine mul_ne_zero_iff.1 fun hz ↦ ?_
    rw [← map_det_cyclicFrame, ← map_rootDiscr, ← map_mul, Polynomial.coe_aeval_eq_eval] at hz
    exact ht hz

/-- **The chart over the slice**: the identities of the trinion determine a point with the third
moment matrix on the slice from two matrices. -/
theorem exists_sliceValue {μ Q D : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ} {p q : ℂ}
    (hμ : μ 2 = sliceMatrix p q) (htr : (μ 1).trace = 0)
    (hQ : ∀ k, μ 0 * Q k = ∑ l, μ 2 k l • Q l) (hQ' : μ 0 * Q 2 = Q 2 * (μ 1)ᵀ)
    (hD : ∀ k, (μ 0)ᵀ * D k = ∑ l, μ 2 l k • D l)
    (hadj : (Q 2).adjugateᵀ = -D 0) (hdet : (Q 2).det = 1)
    (htwo : (μ 0 * μ 0).trace = (μ 2 * μ 2).trace) (hthree : (μ 0).det = (μ 2).det) :
    ∃ γ N : Matrix (Fin 3) (Fin 3) ℂ, γ.det = 1 ∧ N.trace = 0 ∧ μ = sliceMoment γ N ∧
      Q = sliceTensor γ N ∧ D = sliceDual γ N ∧ sliceParam N = p ∧ N.det = q := by
  set γ := Q 2
  set N := (μ 1)ᵀ
  have hγ : γ * γ.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hγ' : γ.adjugate * γ = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have h0 : μ 0 = γ * N * γ.adjugate := by rw [← hQ', Matrix.mul_assoc, hγ, mul_one]
  have hp : sliceParam N = p := by
    have : (μ 0 * μ 0).trace = (N * N).trace := by
      rw [h0, show γ * N * γ.adjugate * (γ * N * γ.adjugate) =
        γ * (N * (γ.adjugate * γ) * N) * γ.adjugate by simp only [Matrix.mul_assoc], hγ', mul_one,
        Matrix.trace_mul_cycle, hγ', one_mul]
    rw [sliceParam, ← this, htwo, hμ]
    simp [sliceMatrix, Matrix.trace_fin_three, Matrix.vecHead, Matrix.vecTail]
    ring
  have hq : N.det = q := by
    have : (μ 0).det = N.det := by
      rw [h0, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, hdet]
      simp
    rw [← this, hthree, hμ]
    simp [sliceMatrix, Matrix.det_fin_three]
  have hQ1 : Q 1 = γ * N := by
    have := hQ 2
    rw [hQ', hμ] at this
    simp [sliceMatrix, Fin.sum_univ_three] at this
    exact this.symm
  have hQ0 : Q 0 = γ * (N * N - sliceParam N • 1) := by
    have := hQ 1
    rw [h0, hQ1, hμ] at this
    simp [sliceMatrix, Fin.sum_univ_three] at this
    rw [show γ * N * γ.adjugate * (γ * N) = γ * (N * N) by
      rw [show γ * N * γ.adjugate * (γ * N) = γ * (N * (γ.adjugate * γ) * N) by
        simp only [Matrix.mul_assoc], hγ', mul_one]] at this
    rw [mul_sub, this, hp, mul_smul_comm, mul_one, add_sub_cancel_right]
  have hD0 : D 0 = -γ.adjugateᵀ := by rw [hadj, neg_neg]
  have hT : (μ 0)ᵀ * γ.adjugateᵀ = γ.adjugateᵀ * Nᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h0, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hγ', one_mul]
  have hD1 : D 1 = -(γ.adjugateᵀ * Nᵀ) := by
    have := hD 0
    rw [hD0, mul_neg, hT, hμ] at this
    simp [sliceMatrix, Fin.sum_univ_three] at this
    exact this.symm
  have hD2 : D 2 = -(γ.adjugateᵀ * (Nᵀ * Nᵀ - sliceParam N • 1)) := by
    have := hD 1
    rw [hD1, mul_neg, ← Matrix.mul_assoc, hT, hμ] at this
    simp [sliceMatrix, Fin.sum_univ_three, hD0] at this
    rw [mul_sub, ← Matrix.mul_assoc, mul_smul_comm, mul_one, hp, neg_sub]
    linear_combination (norm := module) -this
  refine ⟨γ, N, hdet, by rw [Matrix.trace_transpose, htr], ?_, ?_, ?_, hp, hq⟩ <;> funext k <;>
    fin_cases k
  · exact h0
  · exact (Matrix.transpose_transpose _).symm
  · simp [sliceMoment, hμ, hp, hq]
  · exact hQ0
  · exact hQ1
  · rfl
  · exact hD0
  · exact hD1
  · exact hD2

end GarsideBaxter.MooreTachikawa.SlThree

end

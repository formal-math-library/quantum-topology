/-
Positive definite integer matrices.
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# Positive definite integer matrices

A symmetric integer matrix with unit determinant whose quadratic form is positive at every nonzero
integer vector is positive definite over the real numbers and has determinant one: integer
vectors are dense up to scaling, so the real matrix is positive semidefinite, and it is invertible.

## Main results

* `Matrix.posDef_map_intCast_of_forall_pos`
* `Matrix.det_eq_one_of_forall_pos`
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- A symmetric integer matrix with unit determinant that is positive at nonzero integer vectors is
positive definite over the real numbers. -/
theorem posDef_map_intCast_of_forall_pos (hA : A.IsSymm) (hdet : IsUnit A.det)
    (hpos : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) :
    (A.map (Int.castRingHom ℝ)).PosDef := by
  set B : Matrix ι ι ℝ := A.map (Int.castRingHom ℝ) with hB
  have hH : B.IsHermitian := by
    ext i j
    simpa [B] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hA i) j)
  have hint : ∀ x : ι → ℤ, 0 ≤ (fun i => (x i : ℝ)) ⬝ᵥ B *ᵥ fun i => (x i : ℝ) := fun x => by
    have h : (fun i => (x i : ℝ)) ⬝ᵥ B *ᵥ (fun i => (x i : ℝ)) = ((x ⬝ᵥ A *ᵥ x : ℤ) : ℝ) := by
      simp [B, dotProduct, mulVec]
    rw [h]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact_mod_cast (hpos x hx).le
  have hrat : ∀ x : ι → ℚ, 0 ≤ (fun i => (x i : ℝ)) ⬝ᵥ B *ᵥ fun i => (x i : ℝ) := fun x => by
    obtain ⟨⟨N, hN⟩, hx⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    choose y hy using hx
    have hN0 : (N : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hN)
    have hval : (fun i => (y i : ℝ)) = (N : ℝ) • fun i => (x i : ℝ) := funext fun i => by
      have := congrArg (Rat.cast : ℚ → ℝ) (hy i)
      simpa using this
    have h := hint y
    rw [hval, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right (by linarith) (mul_self_pos.2 hN0)
  have hsemi : B.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => by
    have hcl : IsClosed {v : ι → ℝ | 0 ≤ v ⬝ᵥ B *ᵥ v} :=
      isClosed_le continuous_const
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
    have hdense : DenseRange (Pi.map fun _ : ι => ((↑) : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    simpa using hdense.induction_on v hcl hrat
  refine hsemi.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det B).2 ?_)
  have : B.det = Int.castRingHom ℝ A.det := ((Int.castRingHom ℝ).map_det A).symm
  rw [this]
  exact hdet.map _

/-- A symmetric integer matrix with unit determinant that is positive at nonzero integer vectors
has determinant one. -/
theorem det_eq_one_of_forall_pos (hA : A.IsSymm) (hdet : IsUnit A.det)
    (hpos : ∀ x : ι → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) : A.det = 1 := by
  have h := (posDef_map_intCast_of_forall_pos hA hdet hpos).det_pos
  have hc : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det A).symm
  rw [hc] at h
  rcases Int.isUnit_eq_one_or hdet with h1 | h1
  · exact h1
  · rw [h1] at h; norm_num at h

end Matrix

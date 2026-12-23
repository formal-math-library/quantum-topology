import Canon.Lemmas.LieSuper.EnvelopingValue
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.Lemmas.LieSuper.SmallBases
import Canon.LieSuper.Metrized

/-!
# The rotation algebra with the dot product

The rotation algebra, `ℚ³` with the cross product, is metrized by the dot product, and the
standard basis is orthonormal, so that the Casimir coefficients are those of the identity matrix.
-/

namespace LieSuperalgebraB

namespace Witness

open Matrix

/-- The rotation algebra is metrized by the dot product. -/
theorem isMetrized_rotation_dotForm : rotation.IsMetrized dotForm := by
  refine ⟨⟨fun x hx => dotProduct_eq_zero_iff.1 fun y => hx y,
    fun y hy => dotProduct_eq_zero_iff.1 fun x => (dotProduct_comm y x).trans (hy x)⟩, ?_, ?_, ?_⟩
  · intro x _ y hy
    rw [eq_zero_of_mem_evenPart_one hy]
    simp
  · intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_mul]
      exact dotProduct_comm x y
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp
  · intro x y z
    change crossProduct x y ⬝ᵥ z = x ⬝ᵥ crossProduct y z
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation]

/-- The Casimir coefficients of the dot product in the standard basis of the rotation algebra:
the identity matrix. -/
theorem casimirMatrix_dotForm_rotationBasis (i j : Fin 3) :
    casimirMatrix dotForm rotationBasis.basis i j = if i = j then 1 else 0 := by
  have h : LinearMap.BilinForm.toMatrix rotationBasis.basis dotForm = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, rotationBasis_basis, dotForm_apply,
      Pi.basisFun_apply, Pi.basisFun_apply, single_dotProduct, one_mul, Pi.single_apply,
      Matrix.one_apply]
  unfold casimirMatrix
  rw [h, inv_one, Matrix.one_apply]

/-- The Casimir coefficients of minus the dot product in the standard basis of the rotation
algebra: minus the identity matrix. -/
theorem casimirMatrix_neg_dotForm_rotationBasis (i j : Fin 3) :
    casimirMatrix (-dotForm) rotationBasis.basis i j = if i = j then -1 else 0 := by
  have h : LinearMap.BilinForm.toMatrix rotationBasis.basis (-dotForm) = -1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, rotationBasis_basis, LinearMap.neg_apply,
      LinearMap.neg_apply, dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      single_dotProduct, one_mul, Pi.single_apply, Matrix.neg_apply, Matrix.one_apply]
  unfold casimirMatrix
  rw [h, Matrix.inv_eq_left_inv (neg_mul_neg 1 1 |>.trans (one_mul 1)), Matrix.neg_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- The vectors of the standard basis of the rotation algebra. -/
theorem rotationBasis_basis_apply :
    rotationBasis.basis 0 = ![1, 0, 0] ∧ rotationBasis.basis 1 = ![0, 1, 0] ∧
      rotationBasis.basis 2 = ![0, 0, 1] := by
  rw [rotationBasis_basis]
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- A sum over pairs of vectors of the standard basis of the rotation algebra with coefficients
`c` on the diagonal and `0` elsewhere is `c` times the sum of the squares `e₀² + e₁² + e₂²` in
the universal enveloping algebra. -/
theorem sum_smul_ι_mul_ι_rotationBasis (Ω : Fin 3 → Fin 3 → ℚ) (c : ℚ)
    (hΩ : ∀ i j, Ω i j = if i = j then c else 0) :
    ∑ i, ∑ j, Ω i j • (LieSuper.UniversalEnveloping.ι rotation (rotationBasis.basis i) *
        LieSuper.UniversalEnveloping.ι rotation (rotationBasis.basis j)) =
      c • (LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] *
            LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] +
          LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] *
            LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] +
          LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] *
            LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1]) := by
  obtain ⟨h0, h1, h2⟩ := rotationBasis_basis_apply
  simp only [hΩ, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Fin.sum_univ_three, h0, h1, h2, smul_add]

/-- The unit of the universal enveloping algebra of the rotation algebra is not zero. -/
theorem one_ne_zero_rotation : (1 : LieSuper.UniversalEnveloping rotation) ≠ 0 := by
  intro h
  have h2 := congrArg rotationAd h
  rw [map_one, map_zero] at h2
  have h3 := congrArg (fun f : Module.End ℚ (Fin 3 → ℚ) => f ![1, 0, 0] 0) h2
  simp at h3

/-- The form with weights `1, 1, 2` on `ℚ³` is non-degenerate. -/
theorem diagForm_nondegenerate : (diagForm ![1, 1, 2]).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 := hx ![1, 0, 0]
    have h1 := hx ![0, 1, 0]
    have h2 := hx ![0, 0, 1]
    rw [diagForm_apply] at h0 h1 h2
    simp at h0 h1 h2
    funext k
    fin_cases k <;> simp [h0, h1, h2]
  · have h0 := hy ![1, 0, 0]
    have h1 := hy ![0, 1, 0]
    have h2 := hy ![0, 0, 1]
    rw [diagForm_apply] at h0 h1 h2
    simp at h0 h1 h2
    funext k
    fin_cases k <;> simp [h0, h1, h2]

/-- The form with weights `1, 1, 2` on `ℚ³` does not metrize the rotation algebra: it is not
invariant. -/
theorem not_isMetrized_rotation_diagForm : ¬ rotation.IsMetrized (diagForm ![1, 1, 2]) := by
  intro h
  have h1 := h.invariant ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]
  rw [rotation_bracket, rotation_bracket, diagForm_apply, diagForm_apply] at h1
  simp [cross_apply] at h1

end Witness

end LieSuperalgebraB

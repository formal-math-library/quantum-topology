/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Equivariant projections on the Lie algebra

For a group of unitary matrices the orthogonal projection of the matrices on the Lie algebra
commutes with conjugation.

## Main results

* `KTheory.ConjugationTwisting.form_smul`: conjugation preserves the form.
* `KTheory.ConjugationTwisting.exists_equivariantProjection`: the projection.
-/

open scoped Matrix.Norms.L2Operator ComplexConjugate RealInnerProductSpace

noncomputable section

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The form is the real part of the trace of `Aᴴ A`. -/
theorem form_eq_re_trace (A : MatrixConj G) :
    MatrixConj.form A = (Matrix.trace (star A.out * A.out)).re := by
  rw [MatrixConj.form, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.normSq_apply]

/-- **Conjugation preserves the form.** -/
theorem form_smul (g : G) (A : MatrixConj G) : MatrixConj.form (g • A) = MatrixConj.form A := by
  have h : star (toMatrix G g) * toMatrix G g = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (g : Matrix.unitaryGroup n ℂ).2
  rw [form_eq_re_trace, form_eq_re_trace]
  change (Matrix.trace (star (toMatrix G g * A.out * star (toMatrix G g)) *
    (toMatrix G g * A.out * star (toMatrix G g)))).re = _
  rw [star_mul, star_mul, star_star, show toMatrix G g * (star A.out * star (toMatrix G g)) *
      (toMatrix G g * A.out * star (toMatrix G g)) =
      toMatrix G g * star A.out * (star (toMatrix G g) * toMatrix G g) * A.out *
        star (toMatrix G g) by simp only [mul_assoc], h, mul_one, Matrix.trace_mul_comm,
    ← mul_assoc, ← mul_assoc, h, one_mul]

/-- Conjugation by an element as a real linear map of the matrices. -/
def conjLinear (g : G) : MatrixConj G →ₗ[ℝ] MatrixConj G where
  toFun A := g • A
  map_add' A B := by
    change toMatrix G g * (A.out + B.out) * star (toMatrix G g) = _
    rw [mul_add, add_mul]
    rfl
  map_smul' c A := by
    change toMatrix G g * (c • A.out) * star (toMatrix G g) = _
    rw [mul_smul_comm, smul_mul_assoc]
    rfl

/-- The entries of a matrix as a vector of a real inner product space. -/
def entries : MatrixConj G ≃ₗ[ℝ] PiLp 2 fun _ : n × n => ℂ where
  toFun A := WithLp.toLp 2 fun p => A.out p.1 p.2
  invFun v := MatrixConj.mk fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The form is the square of the norm of the entries. -/
theorem norm_entries_sq (A : MatrixConj G) : ‖entries A‖ ^ 2 = MatrixConj.form A := by
  rw [PiLp.norm_sq_eq_of_L2, MatrixConj.form, Fintype.sum_prod_type]
  simp only [Complex.normSq_eq_norm_sq]
  rfl

/-- Conjugation preserves the inner product of the entries. -/
theorem inner_entries_smul (g : G) (A B : MatrixConj G) :
    ⟪entries (g • A), entries (g • B)⟫ = ⟪entries A, entries B⟫ := by
  have h : ∀ C : MatrixConj G, ‖entries (g • C)‖ = ‖entries C‖ := fun C => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_entries_sq, norm_entries_sq, form_smul]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h, h,
    show entries (g • A) + entries (g • B) = entries (g • (A + B)) by
      rw [← map_add]; exact congrArg entries ((conjLinear g).map_add A B).symm, h, map_add]

/-- The orthogonal projection on the Lie algebra. -/
theorem exists_orthogonalProjection :
    ∃ π : MatrixConj G →ₗ[ℝ] AdjointSpace G, ∀ A (B : AdjointSpace G),
      ⟪entries B.out, entries A - entries (π A).out⟫ = 0 := by
  let K : Submodule ℝ (PiLp 2 fun _ : n × n => ℂ) :=
    (adjointSubspace G).map (entries (G := G)).toLinearMap
  have hK : ∀ v, (entries (G := G)).symm (K.starProjection v) ∈ adjointSubspace G := fun v => by
    obtain ⟨A, hA, hAv⟩ := Submodule.mem_map.1 (K.starProjection_apply_mem v)
    rw [← hAv]
    simpa using hA
  refine ⟨((entries (G := G)).symm.toLinearMap ∘ₗ K.starProjection.toLinearMap ∘ₗ
    (entries (G := G)).toLinearMap).codRestrict (adjointSubspace G) fun A => hK _,
      fun A B => ?_⟩
  show ⟪entries B.out, entries A - entries (entries.symm (K.starProjection (entries A)))⟫ = 0
  rw [LinearEquiv.apply_symm_apply]
  exact K.sub_starProjection_mem_orthogonal (entries A) _ (Submodule.mem_map_of_mem B.2)

/-- **An equivariant projection on the Lie algebra exists.** -/
theorem exists_equivariantProjection :
    ∃ π : MatrixConj G →ₗ[ℝ] AdjointSpace G,
      (∀ A : AdjointSpace G, π A.out = A) ∧ ∀ (g : G) A, π (g • A) = g • π A := by
  obtain ⟨π, hπ⟩ := exists_orthogonalProjection (G := G)
  have huniq : ∀ A (B : AdjointSpace G),
      (∀ C : AdjointSpace G, ⟪entries C.out, entries A - entries B.out⟫ = 0) → π A = B := by
    intro A B hB
    have h := sub_eq_zero.2 ((hB (π A - B)).trans (hπ A (π A - B)).symm)
    rw [← inner_sub_right, sub_sub_sub_cancel_left] at h
    have e : entries (π A - B).out = entries (π A).out - entries B.out := map_sub entries _ _
    rw [e, inner_self_eq_zero, sub_eq_zero] at h
    exact Subtype.ext (entries.injective h)
  refine ⟨π, fun A => huniq _ _ fun C => by rw [sub_self, inner_zero_right],
    fun g A => huniq _ _ fun C => ?_⟩
  have h := hπ A (g⁻¹ • C)
  rw [inner_sub_right, sub_eq_zero] at h ⊢
  have e : ∀ B : MatrixConj G, ⟪entries C.out, entries (g • B)⟫ =
      ⟪entries (g⁻¹ • C).out, entries B⟫ := fun B => by
    rw [show C.out = g • (g⁻¹ • C).out from (smul_inv_smul g C.out).symm, inner_entries_smul]
  rw [e]
  exact h.trans (e _).symm

end KTheory.ConjugationTwisting

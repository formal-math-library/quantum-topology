/-
Isotropic lines, the symplectic plane, and signatures of forms in dimension one.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Real.Basic

/-!
# Isotropic lines, the symplectic plane, and signatures in dimension one

Small facts used to compute signatures of forms attached to lines in a space with an
alternating form.

* `QuadraticMap.equivalent_of_ker_eq_of_comp_eq`: two quadratic forms whose pull-backs along two
  surjective linear maps with the same kernel agree are equivalent.
* `QuadraticForm.sigPos_eq_one_of_finrank_le_one`, `QuadraticForm.sigNeg_eq_zero_of_finrank_le_one`:
  a real quadratic form with a positive value on a space of dimension at most one has one
  positive and no negative direction.
* `LinearMap.BilinForm.apply_eq_zero_of_mem_span_singleton`: an alternating form vanishes on
  every line.
* `SymplecticPlaneModel.form`: the form `x₁ y₂ - x₂ y₁` on the plane `ℝ × ℝ`.
-/

open Module

namespace QuadraticMap

variable {P U₁ U₂ : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup U₁] [Module ℝ U₁]
  [AddCommGroup U₂] [Module ℝ U₂]

/-- Two quadratic forms `Q₁` on `U₁` and `Q₂` on `U₂` are equivalent if there are surjective linear
maps `f₁ : P → U₁` and `f₂ : P → U₂` with the same kernel and `Q₁ (f₁ p) = Q₂ (f₂ p)` for
all `p`. -/
theorem equivalent_of_ker_eq_of_comp_eq {f₁ : P →ₗ[ℝ] U₁} {f₂ : P →ₗ[ℝ] U₂}
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂)
    (hk : LinearMap.ker f₁ = LinearMap.ker f₂) {Q₁ : QuadraticForm ℝ U₁}
    {Q₂ : QuadraticForm ℝ U₂} (h : ∀ p, Q₁ (f₁ p) = Q₂ (f₂ p)) : Equivalent Q₁ Q₂ := by
  let e : U₁ ≃ₗ[ℝ] U₂ := (f₁.quotKerEquivOfSurjective h₁).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hk ≪≫ₗ f₂.quotKerEquivOfSurjective h₂
  have he : ∀ p, e (f₁ p) = f₂ p := fun p => by
    simp [e]
  refine ⟨{ toLinearEquiv := e, map_app' := fun u => ?_ }⟩
  obtain ⟨p, rfl⟩ := h₁ u
  change Q₂ (e (f₁ p)) = Q₁ (f₁ p)
  rw [he, h]

end QuadraticMap

namespace QuadraticForm

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- A real quadratic form that takes a positive value on a space of dimension at most one is
positive definite on a line. -/
theorem sigPos_eq_one_of_finrank_le_one (Q : QuadraticForm ℝ M) (hM : finrank ℝ M ≤ 1) {u : M}
    (hu : 0 < Q u) : sigPos Q = 1 := by
  refine le_antisymm ((sigPos_le_finrank Q).trans hM) ?_
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  rw [← finrank_span_singleton (K := ℝ) hu0]
  refine le_sigPos_of_posDef Q ?_
  rintro ⟨x, hx⟩ hx0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx0
  simp only [QuadraticMap.restrict_apply, QuadraticMap.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.2 hc) hu

/-- A real quadratic form that takes a positive value on a space of dimension at most one is
negative definite on no line. -/
theorem sigNeg_eq_zero_of_finrank_le_one (Q : QuadraticForm ℝ M) (hM : finrank ℝ M ≤ 1) {u : M}
    (hu : 0 < Q u) : sigNeg Q = 0 := by
  have h₁ := sigPos_eq_one_of_finrank_le_one Q hM hu
  have h₂ := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

end QuadraticForm

namespace LinearMap.BilinForm

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- An alternating form vanishes on the line spanned by a vector. -/
theorem apply_eq_zero_of_mem_span_singleton {ω : LinearMap.BilinForm ℝ W} (hω : ∀ x, ω x x = 0)
    (v : W) : ∀ x ∈ ℝ ∙ v, ∀ y ∈ ℝ ∙ v, ω x y = 0 := by
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  simp [hω v]

end LinearMap.BilinForm

namespace SymplecticPlaneModel

/-- The symplectic form `ω(x, y) = x₁ y₂ - x₂ y₁` on the plane `ℝ × ℝ`. -/
noncomputable def form : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) -
    LinearMap.BilinForm.linMulLin (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)

@[simp]
theorem form_apply (x y : ℝ × ℝ) : form x y = x.1 * y.2 - x.2 * y.1 :=
  rfl

/-- The form of the plane is alternating. -/
theorem form_self (x : ℝ × ℝ) : form x x = 0 := by
  rw [form_apply]
  ring

/-- The form of the plane is antisymmetric. -/
theorem form_antisymm (x y : ℝ × ℝ) : form x y = -form y x := by
  rw [form_apply, form_apply]
  ring

/-- The form of the plane vanishes on every line. -/
theorem form_line (v : ℝ × ℝ) : ∀ x ∈ ℝ ∙ v, ∀ y ∈ ℝ ∙ v, form x y = 0 :=
  LinearMap.BilinForm.apply_eq_zero_of_mem_span_singleton form_self v

end SymplecticPlaneModel

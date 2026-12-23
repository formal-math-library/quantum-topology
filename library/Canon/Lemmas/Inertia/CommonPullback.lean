/-
Quadratic forms with a common pull-back along surjections have equal signature.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Quadratic forms with a common pull-back

Two quadratic forms on finite-dimensional spaces whose pull-backs along surjective linear
maps from one space agree have the same positive and the same negative index: a positive definite
subspace of one lifts, and its image in the other space is positive definite of the same
dimension.

## Main results

* `QuadraticForm.sigPos_eq_of_comp_eq`, `QuadraticForm.sigNeg_eq_of_comp_eq`.
-/

namespace QuadraticForm

variable {𝕜 M V₁ V₂ : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
  [FiniteDimensional 𝕜 V₁] [FiniteDimensional 𝕜 V₂]
  {q₁ : QuadraticForm 𝕜 V₁} {q₂ : QuadraticForm 𝕜 V₂} {p₁ : M →ₗ[𝕜] V₁} {p₂ : M →ₗ[𝕜] V₂}

/-- The positive index does not increase under a common pull-back. -/
theorem sigPos_le_of_comp_eq (h₁ : Function.Surjective p₁) (h : q₁.comp p₁ = q₂.comp p₂) :
    sigPos q₁ ≤ sigPos q₂ := by
  obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef q₁
  obtain ⟨s, hs⟩ := p₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h₁)
  let f : W →ₗ[𝕜] V₂ := (p₂.comp s).comp W.subtype
  have hval : ∀ x : W, q₂ (f x) = q₁ x := fun x => by
    have h' := DFunLike.congr_fun h (s x)
    simp only [QuadraticMap.comp_apply] at h'
    rw [show f x = p₂ (s x) from rfl, ← h']
    exact congrArg q₁ (LinearMap.congr_fun hs x)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    by_contra hne
    have h' := hpos x hne
    rw [QuadraticMap.restrict_apply, ← hval, hx, QuadraticMap.map_zero] at h'
    exact lt_irrefl _ h'
  rw [← hW, (LinearEquiv.ofInjective f hf).finrank_eq]
  refine le_sigPos_of_posDef q₂ fun y hy => ?_
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1 y.2
  have hne : x ≠ 0 := by
    rintro rfl
    exact hy (Subtype.ext (hx.symm.trans f.map_zero))
  have h' := hpos x hne
  rw [QuadraticMap.restrict_apply, ← hval, hx] at h'
  exact h'

/-- Forms with a common pull-back along surjections have the same positive index. -/
theorem sigPos_eq_of_comp_eq (h₁ : Function.Surjective p₁) (h₂ : Function.Surjective p₂)
    (h : q₁.comp p₁ = q₂.comp p₂) : sigPos q₁ = sigPos q₂ :=
  (sigPos_le_of_comp_eq h₁ h).antisymm (sigPos_le_of_comp_eq h₂ h.symm)

/-- Forms with a common pull-back along surjections have the same negative index. -/
theorem sigNeg_eq_of_comp_eq (h₁ : Function.Surjective p₁) (h₂ : Function.Surjective p₂)
    (h : q₁.comp p₁ = q₂.comp p₂) : sigNeg q₁ = sigNeg q₂ :=
  sigPos_eq_of_comp_eq (q₁ := -q₁) (q₂ := -q₂) h₁ h₂ (by
    ext x
    simpa using DFunLike.congr_fun h x)

end QuadraticForm

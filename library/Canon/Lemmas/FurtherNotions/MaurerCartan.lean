/-
The Maurer–Cartan forms and the invariant vector fields of a Lie group.
-/
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.FurtherNotions.MaurerCartan

/-!
# The Maurer–Cartan forms and the invariant vector fields

The Maurer–Cartan forms of a Lie group are dual to its invariant vector fields: the left form takes
a tangent vector to the element of the Lie algebra whose left-invariant vector field passes through
it, and the right form to the one whose right-invariant vector field does.  In a representation they
are the forms `g⁻¹ dg` and `dg g⁻¹` of matrices.

## Main results

* `FurtherNotions.MaurerCartan.leftForm_eq_iff`: the left form.
* `FurtherNotions.MaurerCartan.rightForm_eq_iff`: the right form.
* `FurtherNotions.MaurerCartan.mfderiv_leftForm`, `FurtherNotions.MaurerCartan.mfderiv_rightForm`: both in
  a representation.
-/

open scoped Manifold ContDiff

universe u

namespace FurtherNotions.MaurerCartan

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The left-invariant Maurer–Cartan form**: its value at a tangent vector is the element of the
Lie algebra whose left-invariant vector field passes through the vector. -/
theorem leftForm_eq_iff {g : G} {v : TangentSpace I g} {ξ : GroupLieAlgebra I G} :
    leftForm g v = ξ ↔ mulInvariantVectorField ξ g = v := by
  have h₁ := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => g * h)
    (f := fun h : G => g⁻¹ * h) g (LieGroup.mdifferentiableAt_const_mul g 1)
    (LieGroup.mdifferentiableAt_const_mul g⁻¹ g) (inv_mul_cancel g) v
  have h₂ := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => g⁻¹ * h)
    (f := fun h : G => g * h) 1 (LieGroup.mdifferentiableAt_const_mul g⁻¹ g)
    (LieGroup.mdifferentiableAt_const_mul g 1) (mul_one g) ξ
  rw [show (fun h : G => g * h) ∘ (fun h => g⁻¹ * h) = id from funext (mul_inv_cancel_left g),
    mfderiv_id] at h₁
  rw [show (fun h : G => g⁻¹ * h) ∘ (fun h => g * h) = id from funext (inv_mul_cancel_left g),
    mfderiv_id] at h₂
  constructor
  · rintro rfl
    exact h₁.symm
  · rintro rfl
    exact h₂.symm

/-- **The right-invariant Maurer–Cartan form**: its value at a tangent vector is the element of the
Lie algebra whose right-invariant vector field passes through the vector. -/
theorem rightForm_eq_iff {g : G} {v : TangentSpace I g} {ξ : GroupLieAlgebra I G} :
    rightForm g v = ξ ↔ (mfderiv I I (fun h : G => h * g) 1 ξ : E) = v := by
  have h₁ := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => h * g)
    (f := fun h : G => h * g⁻¹) g (LieGroup.mdifferentiableAt_mul_const g 1)
    (LieGroup.mdifferentiableAt_mul_const g⁻¹ g) (mul_inv_cancel g) v
  have h₂ := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => h * g⁻¹)
    (f := fun h : G => h * g) 1 (LieGroup.mdifferentiableAt_mul_const g⁻¹ g)
    (LieGroup.mdifferentiableAt_mul_const g 1) (one_mul g) ξ
  rw [show (fun h : G => h * g) ∘ (fun h => h * g⁻¹) = id from
    funext fun h => inv_mul_cancel_right h g, mfderiv_id] at h₁
  rw [show (fun h : G => h * g⁻¹) ∘ (fun h => h * g) = id from
    funext fun h => mul_inv_cancel_right h g, mfderiv_id] at h₂
  constructor
  · rintro rfl
    exact h₁.symm
  · rintro rfl
    exact h₂.symm

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {ρ : G →* R}

/-- **The left Maurer–Cartan form in a representation** `ρ` is `ρ⁻¹ dρ`. -/
theorem mfderiv_leftForm (hρ : MDifferentiable I 𝓘(ℝ, R) ρ) (g : G) (v : TangentSpace I g) :
    mfderiv I 𝓘(ℝ, R) ρ 1 (leftForm g v) = ρ g⁻¹ * show R from mfderiv I 𝓘(ℝ, R) ρ g v := by
  have h₁ := mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, R)) (g := ρ) (f := fun h : G => g⁻¹ * h) g
    (hρ 1) (LieGroup.mdifferentiableAt_const_mul g⁻¹ g) (inv_mul_cancel g) v
  have h₂ := mfderiv_comp_apply (I'' := 𝓘(ℝ, R)) (g := ContinuousLinearMap.mul ℝ R (ρ g⁻¹)) g
    (ContinuousLinearMap.mdifferentiableAt _) (hρ g) v
  rw [ContinuousLinearMap.mfderiv_eq] at h₂
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  congr 2
  exact funext fun h => ρ.map_mul g⁻¹ h

/-- **The right Maurer–Cartan form in a representation** `ρ` is `dρ ρ⁻¹`. -/
theorem mfderiv_rightForm (hρ : MDifferentiable I 𝓘(ℝ, R) ρ) (g : G) (v : TangentSpace I g) :
    mfderiv I 𝓘(ℝ, R) ρ 1 (rightForm g v) = (show R from mfderiv I 𝓘(ℝ, R) ρ g v) * ρ g⁻¹ := by
  have h₁ := mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, R)) (g := ρ) (f := fun h : G => h * g⁻¹) g
    (hρ 1) (LieGroup.mdifferentiableAt_mul_const g⁻¹ g) (mul_inv_cancel g) v
  have h₂ := mfderiv_comp_apply (I'' := 𝓘(ℝ, R)) (g := (ContinuousLinearMap.mul ℝ R).flip (ρ g⁻¹)) g
    (ContinuousLinearMap.mdifferentiableAt _) (hρ g) v
  rw [ContinuousLinearMap.mfderiv_eq] at h₂
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  congr 2
  exact funext fun h => ρ.map_mul h g⁻¹

end FurtherNotions.MaurerCartan

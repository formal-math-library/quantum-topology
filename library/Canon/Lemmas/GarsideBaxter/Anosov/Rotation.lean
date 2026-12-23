/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder

/-!
# Rotations of the projective line

`circlePoint` identifies the projective line with the angles modulo `π`, and the rotation by `b`
subtracts `b` from the angle.

## Main definitions

* `GarsideBaxter.Anosov.planeRotation`: the rotation by an angle, in `SL₂(ℝ)`.

## Main statements

* `GarsideBaxter.Anosov.circlePoint_eq_iff`: two angles give one point exactly when they differ by
  a multiple of `π`.
* `GarsideBaxter.Anosov.planeRotation_smul_circlePoint`: the action of a rotation.
-/

open Matrix FockGoncharov Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.Anosov

/-- The rotation by an angle. -/
noncomputable def planeRotation (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two_of]; linear_combination Real.sin_sq_add_cos_sq θ⟩

/-- The matrix of a rotation. -/
theorem coe_planeRotation (θ : ℝ) : (planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :=
  rfl

/-- The rotation by the angle zero is the identity. -/
theorem planeRotation_zero : planeRotation 0 = 1 :=
  Subtype.ext (by simp [coe_planeRotation, Matrix.one_fin_two])

/-- Rotations compose by adding their angles. -/
theorem planeRotation_add (φ ψ : ℝ) :
    planeRotation (φ + ψ) = planeRotation φ * planeRotation ψ := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [coe_planeRotation, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- The inverse of a rotation is the rotation by the opposite angle. -/
theorem planeRotation_inv (θ : ℝ) : (planeRotation θ)⁻¹ = planeRotation (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [← planeRotation_add, add_neg_cancel, planeRotation_zero])

/-- The rotation by `-π` is minus the identity. -/
theorem planeRotation_neg_pi : planeRotation (-Real.pi) = -1 :=
  Subtype.ext (by simp [coe_planeRotation, Matrix.one_fin_two])

/-- A rotation subtracts its angle from that of a unit vector. -/
theorem planeRotation_mulVec (b θ : ℝ) :
    (planeRotation b : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.sin θ, Real.cos θ] =
      ![Real.sin (θ - b), Real.cos (θ - b)] := by
  ext i
  fin_cases i <;>
    simp [coe_planeRotation, Real.cos_sub, Real.sin_sub, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- A matrix moves one point of the circle to another when it moves a vector over the first to a
multiple of a vector over the second. -/
theorem smul_circlePoint_eq {M : SL(2, ℝ)} {α β : ℝ} (c : ℝ)
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.sin α, Real.cos α] =
      c • ![Real.sin β, Real.cos β]) : M • circlePoint α = circlePoint β :=
  (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨c, h.symm⟩

/-- A rotation subtracts its angle from that of a point of the circle. -/
theorem planeRotation_smul_circlePoint (b θ : ℝ) :
    planeRotation b • circlePoint θ = circlePoint (θ - b) :=
  smul_circlePoint_eq 1 (by rw [planeRotation_mulVec, one_smul])

/-- Every point of the projective line has an angle. -/
theorem exists_circlePoint_eq (x : ℙ ℝ (Fin 2 → ℝ)) : ∃ θ, circlePoint θ = x := by
  induction x using Projectivization.ind with
  | h v hv =>
    obtain ⟨r, φ, hr, h0, h1⟩ := exists_eq_smul_sin_cos hv
    refine ⟨φ, ((mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, ?_⟩).symm⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- The angle of a point of the circle has period `π`. -/
theorem circlePoint_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    circlePoint (θ + k * Real.pi) = circlePoint θ := by
  rw [circlePoint, circlePoint, mk_eq_mk_iff']
  refine ⟨(-1) ^ k, ?_⟩
  ext i
  fin_cases i <;> simp [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]

/-- Two angles give one point exactly when they differ by a multiple of `π`. -/
theorem circlePoint_eq_iff {α β : ℝ} :
    circlePoint α = circlePoint β ↔ ∃ m : ℤ, β = α + m * Real.pi := by
  constructor
  · intro h
    rw [circlePoint, circlePoint, mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have h0 : c * Real.sin β = Real.sin α := congrFun hc 0
    have h1 : c * Real.cos β = Real.cos α := congrFun hc 1
    have hs : Real.sin (β - α) = 0 := by
      rw [Real.sin_sub, ← h0, ← h1]
      ring
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    exact (circlePoint_add_int_mul_pi α m).symm

/-- The only angle of `circlePoint 0` in `[0, π)` is zero. -/
theorem eq_zero_of_circlePoint_eq {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi)
    (h : circlePoint θ = circlePoint 0) : θ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, θ = 0 + m * Real.pi := circlePoint_eq_iff.1 h.symm
  have h₁ : (-1 : ℤ) < m := by
    by_contra! hc
    have : (m : ℝ) ≤ -1 := by exact_mod_cast hc
    nlinarith [hθ.1, Real.pi_pos]
  have h₂ : m < 1 := by
    by_contra! hc
    have : (1 : ℝ) ≤ m := by exact_mod_cast hc
    nlinarith [hθ.2, Real.pi_pos]
  simp [show m = 0 by omega]

end GarsideBaxter.Anosov

/-
The holonomy of a connection form along a translation under which it is twisted.
-/
import Canon.Lemmas.Gauge.RemovableSingularity.AxialGauge
import Mathlib.Analysis.Quaternion

/-!
# Unit quaternions, and their transport along parallel lines

* `FurtherProofs.PropertyP.starModule_quaternion`: conjugation of quaternions is linear over the
  real numbers.
* `FurtherProofs.PropertyP.star_eq_inv_of_norm`: unit quaternions are inverted by conjugation.
* `FurtherProofs.PropertyP.mem_unitary_of_norm`: the quaternions of norm one are unitary.
* `FurtherProofs.PropertyP.exists_unitTransport`: transport of unit quaternions along parallel
  lines.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Metric MeasureTheory  Gauge.RadialGauge Gauge.RemovableSingularity

noncomputable section

namespace FurtherProofs.PropertyP

variable {J : Set ℝ}   {q : ℍ[ℝ]}

/-- Conjugation of quaternions is linear over the real numbers. -/
theorem starModule_quaternion : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r u => by rw [star_trivial r]; exact Quaternion.star_smul r u⟩

attribute [local instance] starModule_quaternion

/-- Unit quaternions are inverted by conjugation. -/
theorem star_eq_inv_of_norm {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : star u = u⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
  simp

/-- The quaternions of norm one are unitary. -/
theorem mem_unitary_of_norm {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : u ∈ unitary ℍ[ℝ] := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
  rw [Unitary.mem_iff, star_eq_inv_of_norm hu]
  exact ⟨inv_mul_cancel₀ h0, mul_inv_cancel₀ h0⟩

/-- **Transport of unit quaternions** along parallel lines. -/
theorem exists_unitTransport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : IsOpen D) {e : E} {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ e = 1)
    (hseg : ∀ x ∈ D, ∀ τ ∈ uIcc 0 (ℓ x), x + (τ - ℓ x) • e ∈ D) {A : E → ℍ[ℝ]}
    (hA : ContDiffOn ℝ ∞ A D) (hre : ∀ x ∈ D, (A x).re = 0) :
    ∃ u : E → ℍ[ℝ], ContDiffOn ℝ ∞ u D ∧ (∀ x ∈ D, ‖u x‖ = 1) ∧
      (∀ x ∈ D, fderiv ℝ u x e = -(A x * u x)) ∧ ∀ x ∈ D, ℓ x = 0 → u x = 1 := by
  obtain ⟨u, hu, hd, h1⟩ := exists_verticalTransport hD hℓ hseg hA
  refine ⟨u, hu, fun x hx => ?_, hd, h1⟩
  have h := apply_eq_of_invariant (φ := fun v : ℍ[ℝ] => ‖v‖ ^ 2) hℓ hseg
    (fun y hy => (hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)) hd h1
    (differentiable_id.norm_sq ℝ) (fun y hy => ?_) hx
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h |>.trans norm_one
  · have h2 : ⟪u y, A y * u y⟫ = 0 := by
      rw [Quaternion.inner_def, star_mul, ← mul_assoc, Quaternion.self_mul_star]
      simp [hre y hy]
    rw [(hasStrictFDerivAt_norm_sq (u y)).hasFDerivAt.fderiv]
    simp [h2]

end FurtherProofs.PropertyP

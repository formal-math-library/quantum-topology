/-
The map that identifies the shells round two vertices.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.FurtherProofs.TightWeb.Gluing

/-!
# The identification of the shells

The inversion in the unit sphere, followed by a linear isometry, is smooth off the origin.  It
preserves the orientation when the isometry reverses it.

## Main results

* `FurtherProofs.TightWeb.turn_turn_symm`, `FurtherProofs.TightWeb.turn_symm_turn`
* `FurtherProofs.TightWeb.contDiffAt_turn`
* `FurtherProofs.TightWeb.preservesAt_turn`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable (A : Space ≃ₗᵢ[ℝ] Space)

theorem norm_turn (x : Space) : ‖turn A x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [turn]
  · rw [turn, norm_smul, norm_inv, norm_pow, norm_norm, LinearIsometryEquiv.norm_map, sq,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), mul_one]

/-- The turned inversions by inverse isometries are inverse to each other. -/
theorem turn_turn_symm {x : Space} (hx : x ≠ 0) : turn A (turn A.symm x) = x := by
  rw [turn, norm_turn, turn, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, inv_pow,
    inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), one_smul]

theorem turn_symm_turn {x : Space} (hx : x ≠ 0) : turn A.symm (turn A x) = x :=
  turn_turn_symm A.symm hx

/-- The turned inversion is smooth off the origin. -/
theorem contDiffAt_turn {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (turn A) x :=
  ((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).smul
    A.contDiff.contDiffAt

theorem continuousOn_turn : ContinuousOn (turn A) {0}ᶜ := fun _ hx ↦
  (contDiffAt_turn A hx).continuousAt.continuousWithinAt

variable {A}

/-- The turned inversion keeps the tripod. -/
theorem turn_mem_tripod (hA : A '' tripod = tripod) {x : Space} (hx : x ∈ tripod) :
    turn A x ∈ tripod := by
  obtain ⟨h2, k, t, ht, h0, h1⟩ : A x ∈ tripod := hA.subset (mem_image_of_mem A hx)
  have hn : 0 ≤ (‖x‖ ^ 2)⁻¹ := by positivity
  refine ⟨?_, k, (‖x‖ ^ 2)⁻¹ * t, mul_nonneg hn ht, ?_, ?_⟩
  · simp [turn, h2]
  · simp only [turn, PiLp.smul_apply, smul_eq_mul, h0, mul_assoc]
  · simp only [turn, PiLp.smul_apply, smul_eq_mul, h1, mul_assoc]

/-- The turned inversion preserves the orientation when the isometry reverses it. -/
theorem preservesAt_turn (hA : LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) < 0) {x : Space}
    (hx : x ≠ 0) : (Manifold.Orientation.euclidean 3).PreservesAt (.euclidean 3) (turn A) x := by
  have h := Manifold.Orientation.PreservesAt.comp_inversion hx
    ((Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff A.toContinuousLinearEquiv).2
      hA _) A.toContinuousLinearEquiv.mdifferentiableAt
  have e : turn A = A ∘ EuclideanGeometry.inversion 0 1 :=
    funext fun y ↦ by simp [turn, EuclideanGeometry.inversion]
  rw [Manifold.Orientation.neg_neg] at h
  rw [e]
  exact h

end FurtherProofs.TightWeb

/-
A radial diffeomorphism of space that shrinks a ball.
-/
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Shrinking a ball along the rays

## Main result

* `FurtherProofs.SingularCube.exists_diffeomorph_shrink`: a radial diffeomorphism of space that
  is the identity near the origin and far from it and carries the ball of radius two into the unit
  ball.
-/

open Filter Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- An increasing function that is the identity outside an interval and decreases `2` to a number
below `1`, with its inverse. -/
private theorem exists_shrinkProfile :
    ∃ τ ν : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ ν ∧ StrictMono τ ∧ (∀ x, ν (τ x) = x) ∧
      (∀ x, τ (ν x) = x) ∧ (∀ x ≤ 15 / 16, τ x = x) ∧ (∀ x, 3 ≤ x → τ x = x) ∧
        τ 2 ≤ 31 / 32 := by
  obtain ⟨μ, h1, h2, h3, h4, h5⟩ := Manifold.exists_pushProfile (x₀ := 5 / 16) (x₁ := 31 / 96)
    (a := 2 / 3) (x₂ := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have h6 : ∀ x, HasDerivAt (fun x => 3 * μ (x / 3)) (deriv μ (x / 3)) x := fun x => by
    have := (((h1.differentiable (by simp) (x / 3)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const 3)).const_mul 3)
    refine this.congr_deriv ?_
    ring
  have h7 : ∀ x ≤ 15 / 16, 3 * μ (x / 3) = x := fun x hx => by
    rw [h3 _ (by linarith)]
    ring
  have h8 : ∀ x, 3 ≤ x → 3 * μ (x / 3) = x := fun x hx => by
    rw [h4 _ (by linarith)]
    ring
  obtain ⟨τ, h9, h10, h11, h12⟩ := RescalingAdjust.exists_inverse (F := fun x => 3 * μ (x / 3))
    (contDiff_const.mul (h1.comp (contDiff_id.div_const 3)))
    (fun x => (h2 (x / 3)).trans_eq (h6 x).deriv.symm)
    (tendsto_id.congr' ((eventually_le_atBot (15 / 16)).mono fun x hx => (h7 x hx).symm))
    (tendsto_id.congr' ((eventually_ge_atTop 3).mono fun x hx => (h8 x hx).symm))
  have h13 : StrictMono τ := strictMono_of_deriv_pos h10
  refine ⟨τ, fun x => 3 * μ (x / 3), h9, contDiff_const.mul (h1.comp (contDiff_id.div_const 3)),
    h13, h12, h11, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simpa [h7 x hx] using h11 x
  · simpa [h8 x hx] using h11 x
  · rw [← h11 (31 / 32)]
    refine h13.monotone ?_
    have := h5 (31 / 32 / 3) (by norm_num)
    linarith

/-- A diffeomorphism of space along the rays that moves only points of a spherical shell and
carries the ball of radius two into the unit ball. -/
theorem exists_diffeomorph_shrink :
    ∃ (ρ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (C : Set (EuclideanSpace ℝ (Fin 3))), IsCompact C ∧ (∀ p ∉ C, ρ p = p) ∧
        (∀ p, ‖p‖ ≤ 15 / 16 → ρ p = p) ∧ (∀ p, ‖p‖ ≤ 2 → ‖ρ p‖ ≤ 31 / 32) ∧
          ∀ p, ∃ c > (0 : ℝ), ρ p = c • p := by
  obtain ⟨τ, ν, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_shrinkProfile
  have h9 : ∀ x ≤ 15 / 16, ν x = x := fun x hx => by simpa [h6 x hx] using h4 x
  have h10 : ∀ x, 0 < x → 0 < τ x := fun x hx => by
    simpa [h6 0 (by norm_num)] using h3 hx
  have h11 : ∀ x, 0 < x → 0 < ν x := fun x hx => h3.lt_iff_lt.1 (by
    rwa [h5, h6 0 (by norm_num)])
  have key : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ x ≤ 15 / 16, f x = x) →
      ContDiff ℝ ∞ (Manifold.radialAlong (norm : EuclideanSpace ℝ (Fin 3) → ℝ) f) := by
    intro f hf hf'
    have hf2 : ContDiff ℝ ∞ (Function.uncurry fun _ : ℝ => f) := hf.comp contDiff_snd
    have := Manifold.contDiff_radialAlong (p := (norm : EuclideanSpace ℝ (Fin 3) → ℝ))
      (fun y hy => contDiffAt_norm ℝ hy) continuous_norm norm_zero (fun y => norm_eq_zero.1)
      hf2 (x₀ := 15 / 16) (by norm_num) fun _ => hf'
    exact ContDiff.comp (f := fun y : EuclideanSpace ℝ (Fin 3) => ((0 : ℝ), y)) this
      (contDiff_const.prodMk contDiff_id)
  have norm_smul' : ∀ s : ℝ, 0 ≤ s → ∀ y : EuclideanSpace ℝ (Fin 3), ‖s • y‖ = s * ‖y‖ :=
    fun s hs y => by rw [norm_smul, Real.norm_of_nonneg hs]
  have hfix : ∀ y : EuclideanSpace ℝ (Fin 3), τ ‖y‖ = ‖y‖ → Manifold.radialAlong norm τ y = y :=
    fun y hy => by simp [Manifold.radialAlong, hy]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      ∀ y, ρ y = Manifold.radialAlong norm τ y :=
    ⟨{toFun := Manifold.radialAlong norm τ
      invFun := Manifold.radialAlong norm ν
      left_inv := Manifold.radialAlong_radialAlong norm_nonneg (fun y => norm_eq_zero.1)
        norm_smul' (h6 0 (by norm_num)) h10 h4
      right_inv := Manifold.radialAlong_radialAlong norm_nonneg (fun y => norm_eq_zero.1)
        norm_smul' (h9 0 (by norm_num)) h11 h5
      contMDiff_toFun := (key τ h1 h6).contMDiff
      contMDiff_invFun := (key ν h2 h9).contMDiff }, fun _ => rfl⟩
  refine ⟨ρ, closedBall 0 3, isCompact_closedBall 0 3, fun y hy => (hρ y).trans (hfix y (h7 _ ?_)),
    fun y hy => (hρ y).trans (hfix y (h6 _ hy)), fun y hy => ?_, fun y => ?_⟩
  · simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le
  · rw [hρ, Manifold.apply_radialAlong norm_nonneg (fun y => norm_eq_zero.1) norm_smul'
      (h6 0 (by norm_num)) h10]
    exact (h3.monotone hy).trans h8
  · refine ⟨1 + (τ ‖y‖ - ‖y‖) / ‖y‖, ?_, hρ y⟩
    rcases eq_or_ne ‖y‖ 0 with h | h
    · simp [h]
    · have := h10 _ (lt_of_le_of_ne (norm_nonneg y) h.symm)
      field_simp
      linarith

end FurtherProofs.SingularCube

/-
Rotation and twist along a circle after turns about the normal which are not integers at the end.
-/
import Canon.Lemmas.Kuperberg.FrameTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn

/-!
# Full turns along a circle

A framing is turned along a circle of a surface, about the normal and about its first vector, by
amounts which grow along the circle. If they grow by integers, then the total rotation of the circle
changes by an integer, and the total twist changes by the right amount.

## Main results

* `isCircleRotation_of_screw_of_twist`: the rotation and the twist along the circle.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}

/-- **The rotation and the twist along a circle** after a turn by `a` about the normal and by `ρ`
about the first vector. -/
theorem isCircleRotation_of_screw_of_twist {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hh : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℝ) h (c z))
    (hc0 : ∀ z, h (c z) = 0) {a ρ : ℝ → ℝ} (ha : Continuous a) (hρ : Continuous ρ)
    (hG : ∀ s v, G (c (Circle.exp s)) v = F (c (Circle.exp s))
      (rotor (screw (π * a s) (unitNormal F h (c (Circle.exp s)))) (planeTurn (ρ s) v)))
    (ha0 : a 0 = 0) {d : ℤ} (had : a (2 * π) = d) (hρd : ρ (2 * π) = ρ 0 + (σ - 1) * d)
    (hψ₀ : ∀ z : ℤ, ψ₀ - ρ 0 ≠ z) :
    IsCircleRotation G h c σ (fun s => ϑ s - a s) (fun s => ψ s - a s - ρ s) (θ - d)
      (ψ₀ - ρ 0) := by
  obtain ⟨hsm, hϑc, hψc, hang, hϑ0, hϑ2, hψ0, hψ2, -, hg1, hg2, hg0⟩ := hc
  -- the framing which is turned about the normal only
  have hK : ∀ s v, ((planeTurn (ρ s)).symm.trans (G (c (Circle.exp s)))) v = F (c (Circle.exp s))
      (rotor (screw (π * a s) (unitNormal F h (c (Circle.exp s)))) v) := fun s v => by
    rw [LinearEquiv.trans_apply, hG, LinearEquiv.apply_symm_apply]
  have hGK : ∀ s, twistFrame (fun q => (planeTurn (ρ s)).symm.trans (G q)) (fun _ => ρ s) = G :=
    fun s => funext fun q => LinearEquiv.ext fun v => by simp [twistFrame]
  have hN : ∀ {p : M} {i : Fin 3}, frameGradient F h p i ≠ 0 → gradVec F h p ≠ 0 :=
    fun {p i} hi h0 => hi (by rw [← gradVec_apply, h0]; rfl)
  have hlim : ∀ {f : ℝ → ℝ} {x : ℝ} {s : Set ℝ}, Continuous f → Tendsto f (𝓝[s] x) (𝓝 (f x)) :=
    fun hf => (hf.tendsto _).mono_left nhdsWithin_le_nhds
  have h1 := hN (right_ne_zero_of_mul hg0.ne')
  have e1 := frameGradient_of_screw (G := fun q => (planeTurn (ρ 0)).symm.trans (G q))
    (p := c (Circle.exp 0)) (by rwa [Circle.exp_zero]) (hK 0)
  have e2 := frameGradient_twistFrame (fun q => (planeTurn (ρ 0)).symm.trans (G q)) (fun _ => ρ 0) h
    (c (Circle.exp 0))
  rw [hGK] at e2
  rw [Circle.exp_zero] at e1 e2
  refine ⟨hsm, hϑc.sub ha.continuousOn, (hψc.sub ha.continuousOn).sub hρ.continuousOn,
    fun τ hτ => ?_, by simpa [ha0] using hϑ0.sub (hlim ha), by simpa [had] using hϑ2.sub (hlim ha),
    by simpa [ha0] using (hψ0.sub (hlim ha)).sub (hlim hρ), ?_, hψ₀, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hang τ hτ
    have hNτ : gradVec F h (c (Circle.exp τ)) ≠ 0 := fun h0 => by
      have h3 : ∀ i, frameGradient F h (c (Circle.exp τ)) i = 0 := fun i => by
        rw [← gradVec_apply, h0]
        rfl
      rw [h3, h3] at h2
      exact h2.ne_zero rfl
    have hw : mfderiv I 𝓘(ℝ, ℝ) h (c (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ)) = 0 :=
      (mfderiv_eq_sum_frameGradient F h _ _).trans
        (sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hh _)
          (hsm.mdifferentiableAt (by simp)) hc0)
    set K : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p :=
      fun q => (planeTurn (ρ τ)).symm.trans (G q)
    have h3 := isAngle_of_screw (G := K) hNτ (hK τ) hw h1
    obtain ⟨-, e1, e2⟩ := frameGradient_of_screw (G := K) hNτ (hK τ)
    obtain ⟨-, e3, e4⟩ := frameGradient_twistFrame K (fun _ => ρ τ) h (c (Circle.exp τ))
    have e5 := frameVelocity_twistFrame_cross K (fun _ => ρ τ) h c τ
    have e6 := sum_frameGradient_twistFrame_sq K (fun _ => ρ τ) h (c (Circle.exp τ))
    have e7 : frameVelocity (twistFrame K fun _ => ρ τ) c τ 0 = frameVelocity K c τ 0 := by
      rw [frameVelocity_twistFrame, planeTurn_symm_apply]
      rfl
    rw [hGK] at e3 e4 e5 e6 e7
    refine ⟨?_, ?_⟩
    · rw [e5, e6, e7]
      exact h3
    · have h5 := (h2.rotate (-(2 * π * a τ))).rotate (-(2 * π * ρ τ))
      have e8 : ψ τ + -(2 * π * a τ) / (2 * π) + -(2 * π * ρ τ) / (2 * π) = ψ τ - a τ - ρ τ := by
        have := Real.pi_ne_zero
        field_simp
        ring
      rw [e8, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg] at h5
      rw [e3, e4, e1, e2]
      convert h5 using 1 <;> ring
  · have h2 := (hψ2.sub (hlim ha)).sub (hlim hρ)
    rw [had, hρd] at h2
    convert h2 using 2
    ring
  · rw [e2.2.1, e1.2.1, e1.2.2, hg1, hg2]
    simp
  · rw [e2.2.2, e1.2.1, e1.2.2, hg1, hg2]
    simp
  · rwa [e2.1, e1.1]

end FurtherProofs.KuperbergFramed

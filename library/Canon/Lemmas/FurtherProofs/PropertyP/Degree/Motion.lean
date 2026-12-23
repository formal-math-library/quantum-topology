/-
Manifolds with two ends which are moved by translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# Translations and rotations

The product of the line with a closed manifold which is moved by a circle has translations and
rotations, the motions by complex numbers.  With a projection to the complex numbers other than
zero, the product of the line and the circle, it is a bundle whose fibre is a closed surface.

## Main definitions

* `FurtherProofs.PropertyP.placeRate e ρ`: the derivatives of the time and of the angle.
* `FurtherProofs.PropertyP.IsPlaneMotion G e v ρ μ`: the motions and the projection.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.isConnection_comp`: connections are moved to connections.
* `FurtherProofs.PropertyP.IsPlaneMotion.isExhaustion`: the time gives an exhaustion.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (G : Type*) [Group G] [MulAction G M]

/-- The derivatives of `log ρ / (2 π)` in the frame. -/
def placeRate (e : Fin 4 → (x : M) → TangentSpace I x) (ρ : M → ℂ) (i : Fin 4) (x : M) : ℂ :=
  frameDeriv e i ρ x / (2 * Real.pi * ρ x)

/-- The complex numbers `z` move the manifold `M` by the translation of the time by `re z` and by
`im z` rounds of a circle.  The motions preserve the frame and commute with the group, and two
rounds are the identity.  In the direction `c` they have the velocity with the components
`⟪c, v i⟫`.  The function `ρ` without zeros is a projection to the line and the circle. -/
structure IsPlaneMotion (e : Fin 4 → (x : M) → TangentSpace I x) (v : Fin 4 → M → ℂ) (ρ : M → ℂ)
    (μ : ℂ → M → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ fun p : ℂ × M => μ p.1 p.2
  zero (x : M) : μ 0 x = x
  add (z w : ℂ) (x : M) : μ (z + w) x = μ z (μ w x)
  two_rounds (x : M) : μ (2 * Complex.I) x = x
  smul (g : G) (z : ℂ) (x : M) : μ z (g • x) = g • μ z x
  mfderiv_eq (z : ℂ) (x : M) (i : Fin 4) : mfderiv I I (μ z) x (e i x) = e i (μ z x)
  hasVelocityAt (c : ℂ) (x : M) :
    HasVelocityAt e (fun r : ℝ => μ (r * c) x) (fun i => inner ℝ c (v i x)) 0
  contMDiff_velocity (i : Fin 4) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (v i)
  contMDiff_place : ContMDiff I 𝓘(ℝ, ℂ) ∞ ρ
  place_ne_zero (x : M) : ρ x ≠ 0
  place_eq (z : ℂ) (x : M) : ρ (μ z x) = Complex.exp (2 * Real.pi * z) * ρ x
  isCompact_place : IsCompact {x | ρ x = 1}

variable {G} {e : Fin 4 → (x : M) → TangentSpace I x} {v : Fin 4 → M → ℂ} {ρ : M → ℂ}
  {μ : ℂ → M → M}

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

theorem contMDiff_move (z : ℂ) : ContMDiff I I ∞ (μ z) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

theorem neg_move (z : ℂ) (x : M) : μ (-z) (μ z x) = x := by
  rw [← h.add, neg_add_cancel, h.zero]

theorem move_neg (z : ℂ) (x : M) : μ z (μ (-z) x) = x := by
  rw [← h.add, add_neg_cancel, h.zero]

/-- The motions are diffeomorphisms. -/
theorem isLocalDiffeomorph (z : ℂ) : IsLocalDiffeomorph I I ∞ (μ z) :=
  Diffeomorph.isLocalDiffeomorph (⟨⟨μ z, μ (-z), h.neg_move z, h.move_neg z⟩, h.contMDiff_move z,
    h.contMDiff_move (-z)⟩ : M ≃ₘ^∞⟮I, I⟯ M)

/-- Derivatives of moved functions. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V} {z : ℂ}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f (μ z x)) (i : Fin 4) :
    frameDeriv e i (fun y => f (μ z y)) x = frameDeriv e i f (μ z x) :=
  frameDeriv_eq_of_mfderiv ((h.contMDiff_move z).mdifferentiableAt (by simp))
    (h.mfderiv_eq z x i) hf

/-- **Moved connections** are connections. -/
theorem isConnection_comp {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (z : ℂ) :
    IsConnection I q fun i x => A i (μ z x) := fun i =>
  ⟨(hA i).1.comp (h.contMDiff_move z), fun _ => (hA i).2.1 _, fun g x =>
    (congrArg (A i) (h.smul g z x)).trans ((hA i).2.2 g _)⟩

/-- The curvature of a moved connection. -/
theorem curvature_comp [FiniteDimensional ℝ E] [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (z : ℂ) (i j : Fin 4) (x : M) :
    curvature he (fun i x => A i (μ z x)) i j x = curvature he A i j (μ z x) :=
  curvature_eq_of_mfderiv he he (h.contMDiff_move z) (h.mfderiv_eq z)
    (fun i => (hA i).1.mdifferentiable (by simp) _) i j

/-- Every point is moved to the fibre over one. -/
theorem place_neg_log (x : M) : ρ (μ (-(Complex.log (ρ x) / (2 * Real.pi))) x) = 1 := by
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [h.place_eq, mul_neg, mul_div_cancel₀ _ hπ, Complex.exp_neg,
    Complex.exp_log (h.place_ne_zero x), inv_mul_cancel₀ (h.place_ne_zero x)]

theorem log_norm_place (z : ℂ) (x : M) :
    Real.log ‖ρ (μ z x)‖ = 2 * Real.pi * z.re + Real.log ‖ρ x‖ := by
  rw [h.place_eq, norm_mul, Complex.norm_exp, Real.log_mul (Real.exp_ne_zero _)
    (norm_ne_zero_iff.2 (h.place_ne_zero x)), Real.log_exp]
  simp

theorem contMDiff_log_norm : ContMDiff I 𝓘(ℝ) ∞ fun x => Real.log ‖ρ x‖ := fun x =>
  ((contDiffAt_norm ℝ (h.place_ne_zero x)).log (norm_ne_zero_iff.2 (h.place_ne_zero x))).contMDiffAt
    |>.comp x (h.contMDiff_place x)

/-- The part of the manifold between two times is compact. -/
theorem isCompact_abs_log_le (R : ℝ) : IsCompact {x | |Real.log ‖ρ x‖| ≤ R} := by
  have h1 : IsCompact ((fun p : ℂ × M => μ p.1 p.2) '' (Metric.closedBall 0 (R + 1) ×ˢ
      {x | ρ x = 1})) := ((isCompact_closedBall 0 _).prod h.isCompact_place).image
    h.contMDiff.continuous
  refine h1.of_isClosed_subset (isClosed_le h.contMDiff_log_norm.continuous.abs continuous_const)
    fun x hx => ⟨(Complex.log (ρ x) / (2 * Real.pi), μ (-(Complex.log (ρ x) / (2 * Real.pi))) x),
      ⟨mem_closedBall_zero_iff.2 ?_, h.place_neg_log x⟩, h.move_neg _ x⟩
  have h2 := Complex.norm_le_abs_re_add_abs_im (Complex.log (ρ x))
  have h3 := Complex.abs_arg_le_pi (ρ x)
  have h4 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h5 : |Real.log ‖ρ x‖| ≤ R := hx
  have h6 := abs_nonneg (Real.log ‖ρ x‖)
  rw [Complex.log_re, Complex.log_im] at h2
  rw [norm_div, h4, div_le_iff₀ (by positivity)]
  nlinarith [Real.two_le_pi]

/-- **Other projections**: products with invariant functions of norm one. -/
theorem mul_place {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (hμ : ∀ z x, u (μ z x) = u x) : IsPlaneMotion G e v (fun x => ρ x * u x) μ := by
  have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ρ x * u x :=
    contDiff_mul.comp_contMDiff (h.contMDiff_place.prodMk_space hu)
  refine { h with
    contMDiff_place := h1
    place_ne_zero := fun x => mul_ne_zero (h.place_ne_zero x) (norm_ne_zero_iff.1 (by simp [hu1]))
    place_eq := fun z x => by rw [h.place_eq, hμ, mul_assoc]
    isCompact_place := (h.isCompact_abs_log_le 0).of_isClosed_subset
      (isClosed_eq h1.continuous continuous_const) fun x hx => ?_ }
  have h2 := congrArg norm (hx : ρ x * u x = 1)
  rw [norm_mul, hu1, mul_one, norm_one] at h2
  simp [h2]

/-- **The time gives an exhaustion.** -/
theorem isExhaustion [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) :
    IsExhaustion e fun x => √(1 + Real.log ‖ρ x‖ ^ 2) := by
  have h1 : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have h2 : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => (h1 t).ne'
  have h3 := h2.contMDiff.comp h.contMDiff_log_norm
  have hL : MDifferentiable I 𝓘(ℝ) fun x => Real.log ‖ρ x‖ :=
    h.contMDiff_log_norm.mdifferentiable (by simp)
  refine ⟨h3, fun R => (h.isCompact_abs_log_le R).of_isClosed_subset
    (isClosed_le h3.continuous continuous_const) fun x hx =>
      (Real.abs_le_sqrt (by linarith)).trans hx, ?_⟩
  choose C hC using fun i => h.isCompact_place.exists_bound_of_continuousOn (contMDiff_frameDeriv
    (contMDiffOn_univ.1 (he.contMDiffOn i)) h.contMDiff_log_norm).continuous.continuousOn
  refine ⟨∑ i, |C i|, fun x i => ?_⟩
  -- the slope of the time is invariant
  have h4 : |frameDeriv e i (fun x => Real.log ‖ρ x‖) x| ≤ |C i| := by
    set z := Complex.log (ρ x) / (2 * Real.pi)
    have h5 := h.frameDeriv_comp (z := z) (x := μ (-z) x) (hL _) i
    rw [h.move_neg] at h5
    simp only [h.log_norm_place] at h5
    rw [← h5]
    have h6 := frameDeriv_fun_add e i (mdifferentiableAt_const (c := 2 * Real.pi * z.re))
      (hL (μ (-z) x))
    rw [frameDeriv_fun_const, zero_add] at h6
    exact (congrArg _ h6).trans_le ((hC i _ (h.place_neg_log x)).trans (le_abs_self _))
  have h5 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2))
      (2 * Real.log ‖ρ x‖ / (2 * √(1 + Real.log ‖ρ x‖ ^ 2))) (Real.log ‖ρ x‖) := by
    simpa using ((hasDerivAt_pow 2 (Real.log ‖ρ x‖)).const_add 1).sqrt (h1 _).ne'
  have h6 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
    ((hasMFDerivAt_iff_hasFDerivAt.2 h5.hasFDerivAt).comp x (hL x).hasMFDerivAt).mfderiv
  have h7 : frameDeriv e i (fun x => √(1 + Real.log ‖ρ x‖ ^ 2)) x =
      frameDeriv e i (fun x => Real.log ‖ρ x‖) x *
        (2 * Real.log ‖ρ x‖ / (2 * √(1 + Real.log ‖ρ x‖ ^ 2))) := h6
  rw [h7, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (h4.trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  rw [mul_div_mul_left _ _ two_ne_zero, abs_div, abs_of_pos (Real.sqrt_pos.2 (h1 _))]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

end IsPlaneMotion

end FurtherProofs.PropertyP

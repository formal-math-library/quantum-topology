/-
The meridian discs of the solid tori in the product of the 2-sphere and the circle.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.SphereCircle.Fan

/-!
# The meridian discs as level sets

The disc at which the lines of a fan of a solid torus end lies on a sphere around the origin. So it
is a level set of the distance from the origin, which grows along the radial lines in the surface.

## Main definitions

* `Kuperberg.SphereCircle.shell u`: the squared distance from the origin, near the point `u`.

## Main results

* `Kuperberg.SphereCircle.isNeatAt_disc`: the disc is smooth and transverse to the surface.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric
open Kuperberg.IsPresentedFraming (IsNeatAt)

namespace Kuperberg.SphereCircle

variable {σ a ρ : ℝ} {u : EuclideanSpace ℝ (Fin 3)}

/-- The squared distance from the origin on the branch at the point `u`, minus its value at `u`. -/
noncomputable def shell (u : EuclideanSpace ℝ (Fin 3)) (p : Space) : ℝ :=
  ‖branch u p‖ ^ 2 - ‖u‖ ^ 2

/-- The function `shell` is smooth near its point. -/
theorem contMDiffAt_shell : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (shell u) (proj u) :=
  (ContMDiffAt.comp (g := fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2) (proj u)
    (contDiff_norm_sq ℝ).contMDiff.contMDiffAt contMDiffAt_branch).sub contMDiffAt_const

/-- The function `shell` and its differential in the coordinates of punctured space. -/
theorem eventually_mfderiv_shell (hu : u ≠ 0) : ∀ᶠ v in 𝓝 u,
    v ≠ 0 ∧ MDifferentiableAt model 𝓘(ℝ, ℝ) (shell u) (proj v) ∧
      shell u (proj v) = ‖v‖ ^ 2 - ‖u‖ ^ 2 ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
        (mfderiv model 𝓘(ℝ, ℝ) (shell u) (proj v) (mfderiv (𝓡 3) model proj v w) : ℝ) =
          2 * inner ℝ v w := by
  have h₁ : ∀ᶠ p in 𝓝 (proj u), ContMDiffAt model 𝓘(ℝ, ℝ) 1 (shell u) p :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (contMDiffAt_shell.of_le (by simp))
  filter_upwards [(eventually_branch_proj hu).eventually_nhds,
    (contMDiffAt_proj hu).continuousAt.eventually h₁, isOpen_compl_singleton.mem_nhds hu]
    with v hv hd hv0
  have e : shell u ∘ proj =ᶠ[𝓝 v] fun x => ‖x‖ ^ 2 - ‖u‖ ^ 2 :=
    hv.mono fun x hx => by rw [Function.comp_apply, shell, hx]
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - ‖u‖ ^ 2)
      (2 • innerSL ℝ v) v := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sub_const _
  have hs : MDifferentiableAt model 𝓘(ℝ, ℝ) (shell u) (proj v) := hd.mdifferentiableAt one_ne_zero
  refine ⟨hv0, hs, e.eq_of_nhds, fun w => ?_⟩
  have h := mfderiv_comp v hs (mdifferentiableAt_proj hv0)
  rw [e.mfderiv_eq, mfderiv_eq_fderiv, hf.fderiv] at h
  refine (congrArg (fun L => L w) h).symm.trans ?_
  change (2 : ℕ) • (inner ℝ v w : ℝ) = (2 * inner ℝ v w : ℝ)
  rw [nsmul_eq_mul, Nat.cast_ofNat]

/-- The differential of the function `shell` at its point. -/
theorem mfderiv_shell_ne_zero (hu : u ≠ 0) : mfderiv model 𝓘(ℝ, ℝ) (shell u) (proj u) ≠ 0 := by
  intro h
  obtain ⟨-, -, -, h1⟩ := (eventually_mfderiv_shell hu).self_of_nhds
  have h2 := h1 u
  rw [real_inner_self_eq_norm_sq] at h2
  have h3 : (mfderiv model 𝓘(ℝ, ℝ) (shell u) (proj u) (mfderiv (𝓡 3) model proj u u) : ℝ) = 0 :=
    congrArg (fun L => L (mfderiv (𝓡 3) model proj u u)) h
  exact (mul_pos two_pos (pow_pos (norm_pos_iff.2 hu) 2)).ne (h3.symm.trans h2)

/-- Near its end the circle of radius `a` has the points of the disc at the distance `a`. -/
theorem eventually_shell_eq_zero (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (ha : 0 < a) (hu : ‖u‖ = a) :
    ∀ᶠ p in 𝓝 (proj u), p ∈ range (disc σ ρ a) → shell u p = 0 := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ ha)
  have h0 : branch u (proj u) = u := (eventually_branch_proj hu0).self_of_nhds
  have hc : ContinuousAt (fun p => ‖branch u p‖) (proj u) :=
    (contMDiffAt_branch (u := u)).continuousAt.norm
  filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds (show ‖branch u (proj u)‖ ∈
    Ioo (a / 2) (2 * a) by rw [h0, hu]; exact ⟨by linarith, by linarith⟩))] with p hp
  rintro ⟨z, rfl⟩
  set d := a • (!₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] :
    EuclideanSpace ℝ (Fin 3)) with hd
  change a / 2 < ‖branch u (proj d)‖ ∧ ‖branch u (proj d)‖ < 2 * a at hp
  have hn : ‖d‖ = a := by
    rw [hd, norm_smul, norm_disc_direction hσ hρ z, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have e := eq_of_proj_eq (u := branch u (proj d)) (v := d)
    (norm_pos_iff.1 ((half_pos ha).trans hp.1)) (norm_pos_iff.1 (hn ▸ ha)) (proj_branch hu0 _)
    (by rw [hn]; linarith [hp.1]) (by rw [hn]; linarith [hp.2])
  change ‖branch u (proj d)‖ ^ 2 - ‖u‖ ^ 2 = 0
  rw [e, hn, hu, sub_self]

/-- **The meridian disc is smooth** and transverse to the surface. -/
theorem isNeatAt_disc (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (ha : 0 < a)
    (z : closedBall (0 : ℂ) 1) :
    IsNeatAt model {p | 0 ≤ σ * height p} {p | σ * height p ≤ 0} (range (disc σ ρ a))
      (disc σ ρ a z) := by
  set d : EuclideanSpace ℝ (Fin 3) :=
    !₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] with hd
  set u := a • d with hu_def
  have hun : ‖u‖ = a := by
    rw [hu_def, norm_smul, norm_disc_direction hσ hρ z, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have hu : u ≠ 0 := norm_pos_iff.1 (hun ▸ ha)
  change IsNeatAt model _ _ _ (proj u)
  have hc : Continuous fun t : ℝ => Real.exp t • u := by fun_prop
  have h0 : Tendsto (fun t : ℝ => Real.exp t • u) (𝓝 0) (𝓝 u) := by
    simpa using hc.tendsto 0
  refine ⟨shell u, contMDiffAt_shell, mfderiv_shell_ne_zero hu, ?_, fun hs =>
    ⟨fun t => proj (Real.exp t • u), fun t => ?_, fun t => ?_, by simp, ?_⟩⟩
  · filter_upwards [eventually_shell_eq_zero hσ hρ ha hun] with p hp hpB
    refine ⟨hp, fun h => ?_⟩
    have hn : ‖branch u p‖ = a := by
      rw [shell, hun, sub_eq_zero] at h
      exact (pow_left_inj₀ (norm_nonneg _) ha.le two_ne_zero).1 h
    have hpB' : 0 ≤ σ * height p := hpB
    rw [← proj_branch hu p, height_proj (norm_pos_iff.1 (hn ▸ ha)), mul_left_comm, hn] at hpB'
    rw [← proj_branch hu p]
    exact proj_mem_disc hσ hρ ha (Or.inl hn) ((mul_nonneg_iff_of_pos_left (inv_pos.2 ha)).1 hpB')
  · exact (contMDiffAt_proj (smul_ne_zero (Real.exp_pos t).ne' hu)).comp t
      (Real.contDiff_exp.smul contDiff_const).contMDiff.contMDiffAt
  · have h1 : σ * height (proj u) = 0 :=
      le_antisymm hs ((disc_facts hσ hρ ha).2.1 (mem_range_self z))
    have hσ0 : σ ≠ 0 := fun h => by norm_num [h] at hσ
    have h2 : height (proj (Real.exp t • u)) = 0 := by
      rw [height_proj hu, mul_eq_zero, or_iff_right hσ0, mul_eq_zero,
        or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 hu))] at h1
      rw [height_proj (smul_ne_zero (Real.exp_pos t).ne' hu), PiLp.smul_apply, h1, smul_zero,
        mul_zero]
    exact ⟨by simp [h2], by simp [h2]⟩
  · have e : shell u ∘ (fun t => proj (Real.exp t • u)) =ᶠ[𝓝 0]
        fun t => Real.exp t ^ 2 * a ^ 2 - a ^ 2 := by
      filter_upwards [h0.eventually (eventually_mfderiv_shell hu)] with t ht
      rw [Function.comp_apply, ht.2.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
        hun, mul_pow]
    have h1 : HasDerivAt (fun t => Real.exp t ^ 2 * a ^ 2 - a ^ 2) (2 * a ^ 2) 0 :=
      ((((Real.hasDerivAt_exp 0).pow 2).mul_const _).sub_const _).congr_deriv (by simp)
    rw [e.deriv_eq, h1.deriv]
    positivity

end Kuperberg.SphereCircle

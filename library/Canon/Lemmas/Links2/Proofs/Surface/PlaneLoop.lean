/-
Parametrised loops in the plane and the loops of the plane as a smooth surface.
-/
import Canon.Lemmas.Port.Manifold.PlaneCurves.Loop
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Surface.Loop

/-!
# Loops in the plane

`Port.PlaneCurves.IsLoop c` says that `c : ℝ → ℂ` is a smooth closed curve of period one, regular
and without self-crossings.  The official loops of a smooth surface, `Surface.IsLoop`, are subsets:
the images of the smooth embeddings of the circle.  The curves `c` are the parametrisations by the
angle of these embeddings, so the official loops of the plane are the images of the curves `c`.

## Main statements

* `planeCurve_isLoop_iff`: the curves are the smooth embeddings of the circle.
* `isLoop_iff_exists_planeCurve`: the loops of the plane are the images of the curves.
-/

open scoped Manifold ContDiff
open Function Set

namespace Published2.Links.Surface

/-- Every point of the circle is `exp (2πi t)` for some `t`. -/
private theorem surjective_exp : Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
  Circle.exp_surjective.comp (mul_left_surjective₀ (by positivity))

/-- A curve `c : ℝ → ℂ` is a loop in the sense of `Port.PlaneCurves.IsLoop` exactly when it is
`t ↦ γ (exp (2πi t))` for a smooth embedding `γ` of the circle in the plane. -/
theorem planeCurve_isLoop_iff (c : ℝ → ℂ) :
    Port.PlaneCurves.IsLoop c ↔ ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧ Injective γ ∧
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ z)) ∧
        ∀ t, c t = γ (Circle.exp (2 * Real.pi * t)) := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    let c' : ℝ → ℂ := fun t => c ((2 * Real.pi)⁻¹ * t)
    have hsm : ContDiff ℝ ∞ c' := h.contDiff.comp (contDiff_const.mul contDiff_id)
    have hper : Periodic c' (2 * Real.pi) := fun t => by
      simp only [c']
      rw [mul_add, inv_mul_cancel₀ hπ, h.periodic]
    have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c' t ≠ 0 := fun t h0 => by
      rw [mfderiv_eq_fderiv] at h0
      have h1 : deriv c' t = 0 := by rw [← fderiv_apply_one_eq_deriv, h0]; rfl
      simp only [c'] at h1
      rw [deriv_comp_mul_left] at h1
      exact h.deriv_ne _ ((smul_eq_zero.1 h1).resolve_left (inv_ne_zero hπ))
    obtain ⟨γ, hγ, hd', -, hexp⟩ :=
      _root_.Surface.CircleImmersion.exists_of_periodic hsm.contMDiff hper hd
    refine ⟨γ, hγ, fun z w hzw => ?_, hd', fun t => ?_⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      rw [hexp, hexp] at hzw
      obtain ⟨m, hm⟩ := h.inj _ _ hzw
      refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
      field_simp at hm
      push_cast
      linarith
    · rw [hexp]
      simp only [c']
      rw [inv_mul_cancel_left₀ hπ]
  · rintro ⟨γ, hsm, hinj, hd, hc⟩
    obtain rfl : c = fun t => (γ ∘ Circle.exp) (2 * Real.pi * t) := funext hc
    have hsm' : ContDiff ℝ ∞ (γ ∘ Circle.exp) := (hsm.comp contMDiff_circleExp).contDiff
    refine ⟨hsm'.comp (contDiff_const.mul contDiff_id), fun t => ?_, fun s t hst => ?_,
      fun t h0 => ?_⟩
    · rw [mul_add, mul_one, Circle.periodic_exp.comp γ]
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hst)
      refine ⟨-m, mul_left_cancel₀ hπ ?_⟩
      push_cast
      linarith
    · rw [deriv_comp_mul_left] at h0
      refine Manifold.mfderiv_comp_circleExp_ne_zero (hsm.mdifferentiableAt (by simp)) (hd _)
        (t := 2 * Real.pi * t) ?_
      rw [mfderiv_eq_fderiv]
      exact ContinuousLinearMap.ext_ring
        ((fderiv_apply_one_eq_deriv ..).trans ((smul_eq_zero.1 h0).resolve_left hπ))

/-- The official loops of the plane, as a smooth surface, are the images of the curves of
`Port.PlaneCurves.IsLoop`. -/
theorem isLoop_iff_exists_planeCurve (C : Set ℂ) :
    _root_.Surface.IsLoop (I := 𝓘(ℝ, ℂ)) (.inl ⟨inferInstance⟩) C ↔
      ∃ c, Port.PlaneCurves.IsLoop c ∧ range c = C := by
  constructor
  · rintro ⟨γ, hsm, hinj, hd, rfl⟩
    refine ⟨_, (planeCurve_isLoop_iff _).2 ⟨γ, hsm, hinj, hd, fun t => rfl⟩, ?_⟩
    exact (surjective_exp.range_comp γ)
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨γ, hsm, hinj, hd, hc⟩ := (planeCurve_isLoop_iff c).1 hc
    refine ⟨γ, hsm, hinj, hd, ?_⟩
    rw [funext hc]
    exact (surjective_exp.range_comp γ).symm

end Published2.Links.Surface

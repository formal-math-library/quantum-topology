/-
The derivatives of a solid torus that is glued with its circles exchanged.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Exchanging the two circles of a torus

In a surgery the punctured new solid torus is the punctured old one with the two circles exchanged.
So the derivatives of the new one in its coordinates are those of the old one at other vectors.

## Main results

* `FurtherProofs.SurgeryFrame.mfderiv_eq_of_comp_eq`: derivatives of maps that agree along curves.
* `FurtherProofs.SurgeryFrame.mfderiv_of_swap`: the derivatives on the boundary of a solid torus.
-/

open Set Filter Function
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace FurtherProofs.SurgeryFrame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- If two maps agree along two curves, their derivatives agree on the velocities. -/
theorem mfderiv_eq_of_comp_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → N} {g : W → N} {c : ℝ → V} {d : ℝ → W}
    {c' : V} {d' : W} {t : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, V) I' f (c t))
    (hg : MDifferentiableAt 𝓘(ℝ, W) I' g (d t)) (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t)
    (h : f ∘ c =ᶠ[𝓝 t] g ∘ d) :
    (mfderiv 𝓘(ℝ, V) I' f (c t) c' : E') = mfderiv 𝓘(ℝ, W) I' g (d t) d' := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I' (f ∘ c) t _ :=
    hf.hasMFDerivAt.comp t hc.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I' (g ∘ d) t _ :=
    hg.hasMFDerivAt.comp t hd.hasFDerivAt.hasMFDerivAt
  have h3 := congrArg (fun L : ℝ →L[ℝ] E' => L 1)
    (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h))
  have e1 : ContinuousLinearMap.toSpanSingleton ℝ c' (1 : ℝ) = c' := one_smul ℝ c'
  have e2 : ContinuousLinearMap.toSpanSingleton ℝ d' (1 : ℝ) = d' := one_smul ℝ d'
  exact (congrArg (fun v : V => (mfderiv 𝓘(ℝ, V) I' f (c t) v : E')) e1).symm.trans
    (h3.trans (congrArg (fun v : W => (mfderiv 𝓘(ℝ, W) I' g (d t) v : E')) e2))

/-- **Exchanging the two circles.**  The derivatives on the boundary of a new solid torus in terms
of those of the old one. -/
theorem mfderiv_of_swap {σ φ : ℝ × ℂ → N} {t u r : ℝ} (hr : 0 < r)
    (h : ∀ t u ρ : ℝ, 0 < ρ → σ (t, ρ * Complex.exp (2 * π * u * Complex.I)) =
      φ (u, ρ * Complex.exp (2 * π * t * Complex.I)))
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I' σ (t, r * Complex.exp (2 * π * u * Complex.I)))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I' φ (u, r * Complex.exp (2 * π * t * Complex.I))) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) I' σ (t, r * Complex.exp (2 * π * u * Complex.I)) (1, 0) : E') =
      mfderiv 𝓘(ℝ, ℝ × ℂ) I' φ (u, r * Complex.exp (2 * π * t * Complex.I))
        (0, 2 * π * r * Complex.I * Complex.exp (2 * π * t * Complex.I)) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) I' σ (t, r * Complex.exp (2 * π * u * Complex.I)) (0, 1) : E') =
      mfderiv 𝓘(ℝ, ℝ × ℂ) I' φ (u, r * Complex.exp (2 * π * t * Complex.I))
        (-(Real.sin (2 * π * u) / (2 * π * r)),
          Real.cos (2 * π * u) * Complex.exp (2 * π * t * Complex.I)) := by
  have he : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (2 * π * y * Complex.I))
      (2 * π * Complex.I * Complex.exp (2 * π * x * Complex.I)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 2 * π * (y : ℂ) * Complex.I) (2 * π * Complex.I) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * π : ℂ)).mul_const
        Complex.I
    simpa [mul_comm] using h1.cexp
  have hc : ∀ (x : ℝ) (w : ℂ), HasDerivAt (fun y : ℝ => (y, w)) ((1 : ℝ), (0 : ℂ)) x :=
    fun x w => (hasDerivAt_id x).prodMk (hasDerivAt_const x w)
  have hd : ∀ (s x : ℝ), HasDerivAt
      (fun y : ℝ => (s, (r : ℂ) * Complex.exp (2 * π * y * Complex.I)))
      ((0 : ℝ), 2 * π * r * Complex.I * Complex.exp (2 * π * x * Complex.I)) x := fun s x => by
    have h1 : HasDerivAt (fun y : ℝ => (r : ℂ) * Complex.exp (2 * π * y * Complex.I))
        (2 * π * r * Complex.I * Complex.exp (2 * π * x * Complex.I)) x :=
      ((he x).const_mul (r : ℂ)).congr_deriv (by ring)
    exact (hasDerivAt_const x s).prodMk h1
  have hρ : ∀ (s x : ℝ), HasDerivAt
      (fun y : ℝ => (s, (y : ℂ) * Complex.exp (2 * π * x * Complex.I)))
      ((0 : ℝ), Complex.exp (2 * π * x * Complex.I)) r := fun s x => by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.exp (2 * π * x * Complex.I))
        (Complex.exp (2 * π * x * Complex.I)) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
        (Complex.exp (2 * π * x * Complex.I))
    exact (hasDerivAt_const r s).prodMk h1
  have h1 := mfderiv_eq_of_comp_eq hσ hφ (hc t _) (hd u t)
    (Eventually.of_forall fun y => h y u r hr)
  have h2 := mfderiv_eq_of_comp_eq hσ hφ (hd t u) (hc u _)
    (Eventually.of_forall fun y => h t y r hr)
  have h3 := mfderiv_eq_of_comp_eq hσ hφ (hρ t u) (hρ u t) (by
    filter_upwards [lt_mem_nhds hr] with y hy using h t u y hy)
  refine ⟨h1, ?_⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  set e := Complex.exp (2 * π * u * Complex.I) with hedef
  have hcos : (Real.cos (2 * π * u) - Real.sin (2 * π * u) * Complex.I : ℂ) * e = 1 := by
    rw [hedef, Complex.exp_mul_I]
    push_cast
    linear_combination Complex.cos_sq_add_sin_sq (2 * π * u) -
      Complex.sin (2 * π * u) ^ 2 * Complex.I_sq
  have hv : ((0 : ℝ), (1 : ℂ)) = Real.cos (2 * π * u) • ((0 : ℝ), e) +
      (-(Real.sin (2 * π * u) / (2 * π * r))) • ((0 : ℝ), 2 * π * r * Complex.I * e) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
    push_cast at hcos ⊢
    field_simp
    linear_combination -hcos
  have hw : (-(Real.sin (2 * π * u) / (2 * π * r)),
      Real.cos (2 * π * u) * Complex.exp (2 * π * t * Complex.I)) =
      Real.cos (2 * π * u) • ((0 : ℝ), Complex.exp (2 * π * t * Complex.I)) +
        (-(Real.sin (2 * π * u) / (2 * π * r))) • ((1 : ℝ), (0 : ℂ)) := by
    refine Prod.ext (by simp) (by simp)
  have key : ∀ L₁ L₂ : ℝ × ℂ →L[ℝ] E',
      L₁ (0, e) = L₂ (0, Complex.exp (2 * π * t * Complex.I)) →
      L₁ (0, 2 * π * r * Complex.I * e) = L₂ (1, 0) → L₁ (0, 1) =
        L₂ (-(Real.sin (2 * π * u) / (2 * π * r)),
          Real.cos (2 * π * u) * Complex.exp (2 * π * t * Complex.I)) := fun L₁ L₂ e₁ e₂ => by
    rw [hv, hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e₁, e₂]
  exact key _ _ h3 h2

end FurtherProofs.SurgeryFrame

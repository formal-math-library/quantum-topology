import Canon.Lemmas.Links2.Hyperbolic.ImmersedCurve
import Canon.Lemmas.Links2.Hyperbolic.TangentLift
import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Lemmas.Teichmuller.ShearHolonomy

/-!
# Spin structures and the holonomy of immersed closed curves

On a surface with a global chart in the complex plane, the number of turns of an immersed closed
curve is computed in the half-plane that covers the surface.  On the half-plane itself, the spin
structure and the canonical lift of the holonomy have the same value on every immersed closed curve.
-/

open UpperHalfPlane Manifold Manifold.PuncturedTangentBundle Surface Set
open TopologicalSpace (Opens)
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

attribute [local instance] Complex.finrank_real_complex_fact

/-- An open part of the plane has a global chart. -/
instance (U : Opens ℂ) : HasGlobalChart ℂ U where
  chartAt_eq _ _ := rfl
  chartAt_source x := by simp [Opens.chartAt_eq, chartAt_self_eq]

/-- The half-plane has a global chart. -/
instance : HasGlobalChart ℂ ℍ where
  chartAt_eq _ _ := rfl
  chartAt_source x := by rfl

section Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  [HasGlobalChart ℂ S]

/-- The number of turns of a closed curve in a global chart, computed in the half-plane. -/
theorem exists_turns_of_circle {x₀ : S} {p : ℍ → S} {q : ℂ → ℂ} {q' : ℍ → ℂ} {a ρ : ℍ → ℝ}
    (hq : ∀ z, extChartAt 𝓘(ℝ, ℂ) x₀ (p z) = q z) (hq' : ∀ z : ℍ, HasDerivAt q (q' z) z)
    (ha : Continuous a) (hρ : ∀ z, 0 < ρ z) (haq : ∀ z, q' z = ρ z * (Circle.exp (a z) : ℂ))
    {K : C(Circle, S)} (hK : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => K (Circle.exp t)) t ≠ 0)
    {κ : ℝ → ℍ} (hκ : Continuous κ) (hpκ : ∀ t, p (κ t) = K (Circle.exp (2 * Real.pi * t)))
    (hsm : ContDiff ℝ 1 fun t => (κ t : ℂ)) {M : SL(2, ℝ)} (hM : IsTangentLift κ M)
    (h10 : M 1 0 = 0) :
    ∃ k : ℤ, a (κ 1) + k * (2 * Real.pi) = a (κ 0) +
      Circle.degree ((direction 𝓘(ℝ, ℂ) S).comp (tangentLift K hK hreg)) * (2 * Real.pi) ∧
        (Even k ↔ 0 < M 1 1) := by
  set f := (direction 𝓘(ℝ, ℂ) S).comp (tangentLift K hK hreg) with hf
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  have hdeg := Circle.lift_add_two_pi F.continuous hF 0
  have hd : Differentiable ℝ fun t => (κ t : ℂ) := hsm.differentiable (by simp)
  have hφ : Continuous fun t : ℝ => F (2 * Real.pi * t) - a (κ t) := by fun_prop
  obtain ⟨k, hk, hev⟩ := hM.exists_turns (hd 0) h10 hφ fun t _ => by
    -- the velocity of the curve in the chart
    set v : ℂ := vector (tangentLift K hK hreg (Circle.exp (2 * Real.pi * t))) with hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (vector_ne_zero _)
    have h1 : HasDerivAt (fun s : ℝ => extChartAt 𝓘(ℝ, ℂ) x₀ (K (Circle.exp s))) v
        (2 * Real.pi * t) := by
      have := hasDerivAt_extChartAt_comp (I := 𝓘(ℝ, ℂ)) (f := fun t : ℝ => K (Circle.exp t))
        (s := 2 * Real.pi * t) (hK.mdifferentiableAt (by simp)) x₀
      rwa [← mfderiv_circle_mul_exp K (hK.of_le (by simp)) (2 * Real.pi * t)] at this
    have h2 : HasDerivAt (fun s : ℝ => q (κ s)) ((2 * Real.pi : ℝ) * v) t := by
      have h3 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h4 := h1.scomp t h3
      have e : (fun s : ℝ => q (κ s)) =
          (fun s : ℝ => extChartAt 𝓘(ℝ, ℂ) x₀ (K (Circle.exp s))) ∘ fun s => 2 * Real.pi * s := by
        funext s
        rw [← hq, hpκ]
        rfl
      rw [e]
      simpa using h4
    have h5 : HasDerivAt (fun s : ℝ => q (κ s)) (q' (κ t) * deriv (fun s => (κ s : ℂ)) t) t :=
      (hq' (κ t)).comp t (hd t).hasDerivAt
    have h6 := h5.unique h2
    have h7 : v = ‖v‖ * (Circle.exp (F (2 * Real.pi * t)) : ℂ) := by
      rw [hF]
      have : (f (Circle.exp (2 * Real.pi * t)) : ℂ) = v / ‖v‖ := coe_direction _
      have hv1 : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0.ne'
      rw [this, mul_div_cancel₀ _ hv1]
    refine ⟨2 * Real.pi * ‖v‖ / ρ (κ t), by have := hρ (κ t); positivity, ?_⟩
    have h8 : (ρ (κ t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ _).ne'
    have h9 : (Circle.exp (a (κ t)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    rw [haq] at h6
    refine mul_left_cancel₀ (mul_ne_zero h8 h9) (h6.trans ?_)
    rw [Circle.exp_sub, Circle.coe_div]
    nth_rw 1 [h7]
    push_cast
    field_simp
  refine ⟨k, ?_, hev⟩
  simp only [mul_one, mul_zero, zero_add] at hk hdeg
  linarith

end Chart

/-- On the half-plane the holonomy along every immersed closed curve has a canonical lift. -/
theorem exists_isHolonomyLift_id {K : C(Circle, ℍ)}
    (hK : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => K (Circle.exp t)) t ≠ 0) :
    ∃ M, IsHolonomyLift id id (fun t => K (Circle.exp (2 * Real.pi * t))) M := by
  obtain ⟨κ, hpκ, hκ, hκ'⟩ := exists_curve_of_circle (p := id)
    (Diffeomorph.refl 𝓘(ℝ, ℂ) ℍ ∞).isLocalDiffeomorph isCoveringMap_id Function.surjective_id hK
    hreg
  obtain ⟨M, hM⟩ := exists_isTangentLift (hκ.of_le (by simp)) hκ'
  exact ⟨M, ⟨isCoveringMap_id, continuous_id, fun a => ⟨univ, Filter.univ_mem, injOn_id _⟩,
    fun a b hab => ⟨Homeomorph.refl ℍ, 1, hab, fun _ => rfl, fun c => (one_smul _ c).symm⟩⟩,
    fun t => by simp only [mul_add, mul_one, Circle.exp_add_two_pi], κ,
    continuous_of_coe κ hκ.continuous, hpκ, hκ.of_le (by simp), hκ', hM⟩

/-- **The half-plane**: the canonical lift of the holonomy along an immersed closed curve is `1` or
`-1`, the value of the spin structure on the velocity of the curve. -/
theorem eq_one_and_apply_eq_one_or {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℍ}
    (σ : SpinStructureB 𝓘(ℝ, ℂ) ℍ v₀) {K : C(Circle, ℍ)}
    {hK : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => K (Circle.exp t)}
    {hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => K (Circle.exp t)) t ≠ 0}
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℍ) v₀} {M : SL(2, ℝ)}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift K hK hreg))
    (hM : IsHolonomyLift id id (fun t => K (Circle.exp (2 * Real.pi * t))) M) :
    M = 1 ∧ σ.toMonoidHom g = 1 ∨ M = -1 ∧ σ.toMonoidHom g = -1 := by
  obtain ⟨-, hper, κ, hκ, hκK, hsm, hκ', hMκ⟩ := hM
  have hM1 : M = 1 ∨ M = -1 := by
    obtain h | h := hMκ.eq_or_eq_neg_of_smul_eq (A := 1) (fun t => by
      rw [one_smul]
      exact (hκK t).trans ((hper t).symm.trans (hκK (t + 1)).symm))
      ((hsm.differentiable (by simp)) 0) (hκ' 0)
    exacts [Or.inl h.symm, Or.inr (by rw [h, neg_neg])]
  have h10 : M 1 0 = 0 := by obtain rfl | rfl := hM1 <;> simp
  obtain ⟨k, hk, hev⟩ := exists_turns_of_circle (x₀ := UpperHalfPlane.I) (p := id) (q := id)
    (q' := fun _ => 1) (a := fun _ => 0) (ρ := fun _ => 1) (fun _ => rfl) (fun z => hasDerivAt_id _)
    continuous_const (fun _ => one_pos) (fun _ => by simp) hK hreg hκ hκK hsm hMκ h10
  have h1 : σ.toMonoidHom g = (-1) ^ k := by
    have h2 : k = Circle.degree ((direction 𝓘(ℝ, ℂ) ℍ).comp (tangentLift K hK hreg)) := by
      simpa [Real.pi_ne_zero] using hk
    let ξ : SpinStructureB 𝓘(ℝ, ℂ) ℍ v₀ := ⟨FundamentalGroup.windingSign (direction 𝓘(ℝ, ℂ) ℍ) v₀,
      fun _ _ _ _ hg => windingSign_direction_of_representsLoop_fibreCircle hg,
      isOrientable_of_hasGlobalChart 𝓘(ℝ, ℂ) ℍ⟩
    rw [h2, ← FundamentalGroup.windingSign_of_representsLoop _ hg]
    exact SpinStructureB.apply_eq_of_map_proj_eq_one ξ σ (Subsingleton.elim _ _)
  obtain rfl | rfl := hM1
  · exact Or.inl ⟨rfl, h1.trans (hev.2 (by simp)).neg_one_zpow⟩
  · have h3 : ¬ Even k := fun h => by
      have := hev.1 h
      norm_num at this
    exact Or.inr ⟨rfl, h1.trans (Int.not_even_iff_odd.1 h3).neg_one_zpow⟩

end Teichmuller

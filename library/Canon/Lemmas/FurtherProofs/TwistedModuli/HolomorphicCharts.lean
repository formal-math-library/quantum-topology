/-
Zeros and quotients of holomorphic functions on a manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coordinates
import Canon.Lemmas.FurtherProofs.TwistedModuli.HolomorphicQuotient

/-!
# Zeros and quotients of holomorphic functions

On a manifold with many holomorphic functions the complement of the zeros of a holomorphic function
is connected, and a continuous quotient of holomorphic functions is holomorphic. In holomorphic
coordinates these are statements on functions of several complex variables.

## Main results

* `TwistedModuli.isPreconnected_holomorphic_ne_zero`: the complement of the zeros.
* `TwistedModuli.isHolomorphicFunctionAt_of_mul_eq`: continuous quotients.
-/

open Set Filter Topology FurtherTheory.Faithful
open scoped Manifold ContDiff

namespace TwistedModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {J : M → E → E}

/-- **The complement of the zeros of a holomorphic function is connected.** -/
theorem isPreconnected_holomorphic_ne_zero {O : Set M} (hO : IsOpen O) (hc : IsPreconnected O)
    (hJ : ∀ x ∈ O, HasHolomorphicFunctionsAt I J x) {u : M → ℂ}
    (hu : ∀ x ∈ O, IsHolomorphicFunctionAt I J u x) (hd : O ⊆ closure {x ∈ O | u x ≠ 0}) :
    IsPreconnected {x ∈ O | u x ≠ 0} := by
  refine isPreconnected_of_locally hc (fun x hx => hx.1) hd fun x hx => ?_
  obtain ⟨z, hxz, hz⟩ := exists_isHolomorphicChart (hJ x hx) (finrank_eq_two_mul (hJ x hx))
  have h1 : z.target ∩ z.symm ⁻¹' O ∈ 𝓝 (z x) :=
    (z.isOpen_inter_preimage_symm hO).mem_nhds ⟨z.map_source hxz, by
      rw [mem_preimage, z.left_inv hxz]
      exact hx⟩
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 h1
  have h2 : DifferentiableOn ℂ (fun c => u (z.symm c)) (Metric.ball (z x) r) := fun c hc => by
    have h3 := hz.differentiableAt (z.map_target (hrB hc).1) (hu _ (hrB hc).2)
    rw [z.right_inv (hrB hc).1] at h3
    exact h3.differentiableWithinAt
  refine ⟨z.symm '' Metric.ball (z x) r, (z.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    fun c hc => (hrB hc).1).mem_nhds ⟨z x, Metric.mem_ball_self hr, z.left_inv hxz⟩, ?_⟩
  convert (isPreconnected_ne_zero Metric.isOpen_ball (convex_ball (z x) r) h2).image z.symm
    (z.continuousOn_symm.mono fun c hc => (hrB hc.1).1) using 1
  ext y
  exact ⟨fun ⟨⟨c, hc, hcy⟩, _, hy⟩ => ⟨c, ⟨hc, fun h => hy (hcy ▸ h)⟩, hcy⟩,
    fun ⟨c, hc, hcy⟩ => hcy ▸ ⟨⟨c, hc.1, rfl⟩, (hrB hc.1).2, hc.2⟩⟩

/-- **A continuous quotient of holomorphic functions is holomorphic.** -/
theorem isHolomorphicFunctionAt_of_mul_eq {x : M} (hJ : HasHolomorphicFunctionsAt I J x)
    {φ u w : M → ℂ} (hφ : ∀ᶠ y in 𝓝 x, ContinuousAt φ y)
    (hu : ∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J u y)
    (hw : ∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J w y) (h : ∀ᶠ y in 𝓝 x, u y * φ y = w y)
    (h0 : ∃ᶠ y in 𝓝 x, u y ≠ 0) : IsHolomorphicFunctionAt I J φ x := by
  obtain ⟨z, hx, hz⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  have hs : Tendsto z.symm (𝓝 (z x)) (𝓝 x) := z.tendsto_symm hx
  have ht : ∀ᶠ c in 𝓝 (z x), c ∈ z.target := z.open_target.mem_nhds (z.map_source hx)
  have hd {f : M → ℂ} (hf : ∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J f y) :
      ∀ᶠ c in 𝓝 (z x), ContDiffAt ℝ ∞ (fun c => f (z.symm c)) c ∧
        DifferentiableAt ℂ (fun c => f (z.symm c)) c :=
    (hz.analyticAt hx hf).eventually_analyticAt.mono fun c hc =>
      ⟨(hc.contDiffAt (n := ∞)).restrict_scalars ℝ, hc.differentiableAt⟩
  have h1 := contDiffAt_of_mul_eq (φ := fun c => φ (z.symm c)) (z₀ := z x) ?_ (hd hu) (hd hw)
    (hs.eventually h) ?_
  · have h3 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ φ x :=
      (h1.1.contMDiffAt.comp x (contMDiffAt_pi_space.2 fun a => (hz.holomorphic x hx a).1)
        ).congr_of_eventuallyEq (eventually_of_mem (z.open_source.mem_nhds hx) fun y hy =>
          congrArg φ (z.left_inv hy).symm)
    refine ⟨h3, fun v => ?_⟩
    rw [hz.dComplex_eq hx h3, hz.dComplex_eq hx h3, ← h1.2]
    exact congrArg _ (funext fun a => (hz.holomorphic x hx a).2 v)
  · filter_upwards [hs.eventually hφ, ht] with c hc hct
    exact ContinuousAt.comp (g := φ) hc (z.continuousAt_symm hct)
  · refine (z.continuousAt hx).tendsto.frequently
      ((h0.and_eventually (z.open_source.mem_nhds hx)).mono fun y hy => ?_)
    rw [z.left_inv hy.2]
    exact hy.1

end TwistedModuli

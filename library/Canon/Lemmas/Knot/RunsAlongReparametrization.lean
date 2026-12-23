/-
A link that runs along another link is this link, reparametrised.
-/
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.Knot.RunsAlong
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Links that run along links

If each component of a link runs along another link with the same number of components, then the two
are the same oriented link, in different parametrisations.

## Main results

* `Knot.Link.RunsAlong.exists_parameter`: the parameter of a curve that runs along a link.
* `Knot.Link.isReparametrization_of_runsAlong`.
-/

open Filter Set Function
open scoped Manifold ContDiff Topology

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A curve that runs along a link is a component, in another parametrisation. -/
theorem RunsAlong.exists_parameter {L : Link I M n} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (h : ∀ s, L.RunsAlong γ s) :
    ∃ (a : Fin n) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ ∀ t, γ t = L a (θ t) := by
  have hL : ∀ s, γ s ∈ L.carrier := fun s => by
    obtain ⟨a, φ, -, hφ⟩ := h s
    exact mem_iUnion.2 ⟨a, _, hφ.self_of_nhds.symm⟩
  choose a u hu using fun s => mem_iUnion.1 (hL s)
  choose φ hφ hφu hφL using fun s =>
    L.exists_reparam_at hγ.contMDiffAt (.of_forall hL) (hu s).symm
  let v : ℝ → ℝ := fun s => deriv (φ s) s
  have hv : ∀ s, 0 < v s := fun s =>
    (L.runsAlong_iff ((hφ s).differentiableAt (by simp)) (hφL s)).1 (h s)
  have hφd : ∀ s, ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ (φ s) t := fun s =>
    (((hφ s).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun t ht =>
      ht.differentiableAt (by simp)
  have hvφ : ∀ s, v =ᶠ[𝓝 s] deriv (φ s) := fun s => by
    filter_upwards [(hφL s).eventually_nhds, hφd s] with t h₁ h₂
    obtain ⟨m, hm⟩ := L.exists_eventually_eq_add (hφ t).continuousAt h₂.continuousAt
      (by filter_upwards [hφL t, h₁] with u h h' using h.symm.trans h')
    exact (EventuallyEq.deriv_eq hm).trans (deriv_add_const _)
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s =>
    (((hφ s).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).congr
      (hvφ s).symm
  let θ : ℝ → ℝ := fun t => u 0 + ∫ x in (0 : ℝ)..t, v x
  have hθ : ∀ t, HasDerivAt θ (v t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable _ _)
      (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt).const_add _
  have hθφ : ∀ s, ∃ c, θ =ᶠ[𝓝 s] fun t => φ s t + c := fun s => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hvφ s).and (hφd s))
    obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball s ε).isPreconnected
      (fun t _ => (hθ t).differentiableAt.differentiableWithinAt)
      (fun t ht => (hball t ht).2.differentiableWithinAt)
      fun t ht => (hθ t).deriv.trans (hball t ht).1
    exact ⟨c, hc.eventuallyEq_of_mem (Metric.ball_mem_nhds s hε)⟩
  refine ⟨a 0, θ, contDiff_iff_contDiffAt.2 fun s => ?_, fun t => (hθ t).deriv ▸ hv t, ?_⟩
  · obtain ⟨c, hc⟩ := hθφ s
    exact ((hφ s).add contDiffAt_const).congr_of_eventuallyEq hc
  have := L.t2Space
  refine eq_univ_iff_forall.1 (IsClopen.eq_univ (s := {t | γ t = L (a 0) (θ t)})
    ⟨isClosed_eq hγ.continuous ((L.contMDiff _).continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt)),
      isOpen_iff_mem_nhds.2 fun t ht => ?_⟩ ⟨0, by simp [θ, hu]⟩)
  obtain ⟨c, hc⟩ := hθφ t
  obtain ⟨ha, m, hm⟩ := L.injective (ht.symm.trans (hφL t).self_of_nhds)
  filter_upwards [hφL t, hc] with s h₁ h₂
  have h₃ : θ s = φ t s + m * (2 * Real.pi) := by
    rw [h₂, ← hm, hc.self_of_nhds]
    ring
  rw [h₁, h₃, ← ha]
  exact ((L.periodic (a 0)).int_mul m _).symm

/-- **A link that runs along another link** with as many components is this link, reparametrised. -/
theorem isReparametrization_of_runsAlong {L L' : Link I M n} (h : ∀ i s, L.RunsAlong (L' i) s) :
    L.IsReparametrization L' := by
  choose σ θ hθ hθd hθL using fun i => RunsAlong.exists_parameter (L'.contMDiff i) (h i)
  have hπ := Real.two_pi_pos
  have hper : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi := fun i t => by
    have hlt := strictMono_of_deriv_pos (hθd i) (lt_add_of_pos_right t hπ)
    obtain ⟨-, m, hm⟩ := L.injective ((hθL i _).symm.trans ((L'.periodic i t).trans (hθL i t)))
    have hm0 : (0 : ℝ) < m := pos_of_mul_pos_left (hm ▸ sub_pos.2 hlt) hπ.le
    obtain rfl | hm1 := eq_or_lt_of_le (Int.add_one_le_iff.2 (Int.cast_pos.1 hm0))
    · rw [zero_add, Int.cast_one, one_mul] at hm
      exact sub_eq_iff_eq_add'.1 hm
    · have hm2 : (1 : ℝ) < m := by exact_mod_cast hm1
      obtain ⟨s, hs, hsθ⟩ := intermediate_value_Ioo (lt_add_of_pos_right t hπ).le
        (hθ i).continuous.continuousOn
        (show θ i t + 2 * Real.pi ∈ Ioo (θ i t) (θ i (t + 2 * Real.pi)) from
          ⟨by linarith, by nlinarith⟩)
      obtain ⟨-, k, hk⟩ := L'.injective ((hθL i s).trans
        ((hsθ ▸ L.periodic (σ i) (θ i t)).trans (hθL i t).symm))
      have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ sub_pos.2 hs.1) hπ.le
      have hk1 : (k : ℝ) < 1 := by
        by_contra h
        nlinarith [hs.2]
      have := Int.cast_pos.1 hk0
      have : k < 1 := by exact_mod_cast hk1
      omega
  have hσ : Injective σ := fun i j hij => by
    obtain ⟨ψ, -, -, -, hψ, -⟩ := exists_inverse_reparam (hθ i) (hθd i) (hper i)
    refine (L'.injective (s := ψ (θ j 0)) (t := 0) ?_).1
    rw [hθL, hθL, hψ, hij]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ), θ, fun i =>
    ⟨hθ i, hθd i, hper i, hθL i⟩⟩

end Knot.Link

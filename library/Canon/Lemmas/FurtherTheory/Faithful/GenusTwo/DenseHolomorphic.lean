/-
Holomorphic functions and sections over dense and open sets.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Continuation of holomorphic functions and sections

The differential of a smooth function is continuous, so a smooth section of a holomorphic line
bundle that is holomorphic at the points of a dense set is holomorphic.  A holomorphic function that
vanishes on an open set vanishes near the points of its closure.

## Main results

* `FurtherTheory.Faithful.isHolomorphicFunctionAt_of_dense`
* `FurtherTheory.Faithful.eventually_eq_zero_of_mem_closure`
* `FurtherTheory.Faithful.HolomorphicLine.isHolomorphicAt_of_dense`
-/

open Filter Function Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {J : M → E → E} {m : M} {s : Set M}

/-- A smooth function that is holomorphic at the points of a dense set is holomorphic. -/
theorem isHolomorphicFunctionAt_of_dense (hJ : HasHolomorphicFunctionsAt I J m) (hs : Dense s)
    {f : M → ℂ} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f m)
    (h : ∀ᶠ x in 𝓝 m, x ∈ s → IsHolomorphicFunctionAt I J f x) :
    IsHolomorphicFunctionAt I J f m := by
  obtain ⟨z, hmz, hz⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  have h1 : ContDiffAt ℝ ∞ (fun c => f (z.symm c)) (z m) := by
    refine (ContMDiffAt.comp (z m) ?_ (hz.contMDiffAt_symm hmz)).contDiffAt
    rwa [z.left_inv hmz]
  have h2 (w : Fin _ → ℂ) : ContinuousAt (fun x => fderiv ℝ (fun c => f (z.symm c)) (z x) w) m :=
    (ContinuousAt.comp (g := fderiv ℝ fun c => f (z.symm c)) (f := z)
      (h1.fderiv_right (m := 0) (by simp)).continuousAt (z.continuousAt hmz)).clm_apply
        continuousAt_const
  refine ⟨hf, fun v => ?_⟩
  rw [hz.dComplex_eq hmz hf, hz.dComplex_eq hmz hf]
  simp only [(hz.holomorphic m hmz _).2]
  refine tendsto_nhds_unique_of_frequently_eq (h2 _).tendsto ((h2 _).const_mul Complex.I).tendsto ?_
  refine ((mem_closure_iff_frequently.1 (hs m)).and_eventually
    (h.and (z.open_source.mem_nhds hmz))).mono fun x hx => ?_
  have h3 := (hz.differentiableAt hx.2.2 (hx.2.1 hx.1)).fderiv_restrictScalars ℝ
  rw [h3, ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul, ← map_smul]
  rfl

/-- **Identity theorem**: a holomorphic function that vanishes on an open set vanishes near the
points of its closure. -/
theorem eventually_eq_zero_of_mem_closure (hJ : HasHolomorphicFunctionsAt I J m) {f : M → ℂ}
    (hf : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) {U : Set M} (hU : IsOpen U)
    (hmU : m ∈ closure U) (h0 : ∀ᶠ x in 𝓝 m, x ∈ U → f x = 0) : ∀ᶠ x in 𝓝 m, f x = 0 := by
  obtain ⟨z, hmz, hz⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((z.open_target.eventually_mem (z.map_source hmz)).and
      ((z.tendsto_symm hmz).eventually (hf.eventually_nhds.and h0)))
  have hG : AnalyticOnNhd ℂ (fun c => f (z.symm c)) (Metric.ball (z m) r) := fun c hc => by
    have h1 := hz.analyticAt (z.map_target (hB c hc).1) (hB c hc).2.1
    rwa [z.right_inv (hB c hc).1] at h1
  have hN : z ⁻¹' Metric.ball (z m) r ∩ z.source ∈ 𝓝 m :=
    inter_mem ((z.continuousAt hmz).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
      (z.open_source.mem_nhds hmz)
  obtain ⟨y, hyN, hyU⟩ := mem_closure_iff_nhds.1 hmU _ hN
  have hy0 : ∀ᶠ c in 𝓝 (z y), f (z.symm c) = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hyN.1, (z.tendsto_symm hyN.2).eventually
      (hU.mem_nhds hyU)] with c hc hcU
    exact (hB c hc).2.2 hcU
  have h1 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (z m) r).isPreconnected hyN.1 hy0
  filter_upwards [hN] with x hx
  simpa only [z.left_inv hx.2, Pi.zero_apply] using h1 hx.1

/-- A smooth section of a holomorphic line bundle that is holomorphic at the points of a dense set
is holomorphic. -/
theorem HolomorphicLine.isHolomorphicAt_of_dense {P : Type*} (L : HolomorphicLine I J P)
    (hJ : ∀ m, HasHolomorphicFunctionsAt I J m) (hs : Dense s) {f : P → ℂ} (hf : f ∈ L.sections)
    (h : ∀ x ∈ s, L.IsHolomorphicAt f x) (m : M) : L.IsHolomorphicAt f m := by
  obtain ⟨e, -, -, he⟩ := L.exists_frame m
  obtain ⟨φ, hφ, -, hφs⟩ := he f hf
  exact hφs.self_of_nhds.2 (isHolomorphicFunctionAt_of_dense (hJ m) hs (hφ m)
    (hφs.mono fun x hx hxs => hx.1 (h x hxs)))

end FurtherTheory.Faithful

end

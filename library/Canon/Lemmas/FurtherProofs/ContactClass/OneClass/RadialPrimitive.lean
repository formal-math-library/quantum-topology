/-
A function with the differential of a given one-form along the rays of a parametrisation.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.EmbeddedFactor
import Canon.Lemmas.Manifold.GrayStability.Field

/-!
# Radial primitives

A one-form is not the differential of a function, but on the rays of an immersed piece of a vector
space it is: integrate it along the rays.

## Main results

* `ContactClass.exists_radialPrimitive`: the function on the vector space.
* `ContactClass.exists_radialFunction`: the function on the manifold.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {α : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Radial primitives.**  A smooth one-form is the differential of a function on the rays of a
smooth map of a vector space. -/
theorem exists_radialPrimitive (hα : Manifold.IsSmoothForm I α) {σ : V → N}
    (hσ : ContMDiff 𝓘(ℝ, V) I ∞ σ) :
    ∃ q : V → ℝ, ContDiff ℝ ∞ q ∧ ∀ (a : V) (u : ℝ),
      HasDerivAt (fun u : ℝ => q (u • a)) (α (σ (u • a)) ![mfderiv 𝓘(ℝ, V) I σ (u • a) a]) u := by
  let A : V → V →L[ℝ] ℝ := fun z => GrayTrick.toLinear (Manifold.pullback 𝓘(ℝ, V) I σ α z)
  have hA : ContDiff ℝ ∞ A := (GrayTrick.toLinear (E := V)).contDiff.comp
    ((Manifold.isSmoothForm_self_iff _).1 (hα.pullback hσ))
  have hAv : ∀ z v, A z v = α (σ z) ![mfderiv 𝓘(ℝ, V) I σ z v] := fun z v =>
    (GrayTrick.toLinear_apply _ v).trans ((Manifold.pullback_apply σ α z ![v]).trans
      (congrArg (α (σ z)) (funext fun i => by fin_cases i; rfl)))
  refine ⟨fun z => ∫ s in (0 : ℝ)..1, A (s • z) z,
    contDiff_intervalIntegral_of_contDiff (ψ := fun z s => A (s • z) z)
      ((hA.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst), fun a u => ?_⟩
  have hc : Continuous fun s : ℝ => A (s • a) a :=
    (hA.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have he : (fun u : ℝ => ∫ s in (0 : ℝ)..1, A (s • u • a) (u • a)) =
      fun u => ∫ s in (0 : ℝ)..u, A (s • a) a := funext fun u => by
    have h1 := intervalIntegral.smul_integral_comp_mul_right (fun s : ℝ => A (s • a) a) (a := 0)
      (b := 1) u
    rw [zero_mul, one_mul] at h1
    rw [← h1, ← intervalIntegral.integral_smul]
    simp only [map_smul, smul_smul]
  rw [he, ← hAv]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- **A function with the differential of a one-form on rays.**  Let `χ` immerse a neighbourhood of
the origin of a vector space.  The function has support in a given neighbourhood, and along the
images of the rays it changes as the one-form says. -/
theorem exists_radialFunction [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space N]
    [FiniteDimensional ℝ V] (hα : Manifold.IsSmoothForm I α) {χ : V → N}
    (hχ : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) I ∞ χ z) (hd : Injective (mfderiv 𝓘(ℝ, V) I χ 0))
    {O : Set N} (hO : O ∈ 𝓝 (χ 0)) :
    ∃ f : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ tsupport f ⊆ O ∧ ∀ a : V, ∀ᶠ u : ℝ in 𝓝 0,
      HasDerivAt (fun u : ℝ => f (χ (u • a)))
        (α (χ (u • a)) ![mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => χ (u • a)) u (1 : ℝ)]) u := by
  -- far from the origin the map is changed
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hχ
  let b : ContDiffBump (0 : V) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let σ : V → N := fun z => χ (b z • z)
  have hσ : ContMDiff 𝓘(ℝ, V) I ∞ σ := fun z => by
    refine (hball (b z • z) ?_).comp (f := fun z => b z • z) z
      (b.contDiff.smul contDiff_id).contMDiff.contMDiffAt
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg b.nonneg]
    rcases lt_or_ge ‖z‖ (r / 2) with hz | hz
    · nlinarith [b.le_one (x := z), b.nonneg (x := z), norm_nonneg z]
    · rw [b.zero_of_le_dist (by simpa using hz), zero_mul]
      exact hr
  have hσχ : σ =ᶠ[𝓝 0] χ := by
    filter_upwards [b.eventuallyEq_one] with z hz
    simp only [σ, hz, Pi.one_apply, one_smul]
  obtain ⟨q, hq, hqd⟩ := exists_radialPrimitive hα hσ
  -- coordinates near the image of the origin
  let β : SmoothBumpFunction I (χ 0) := Classical.arbitrary _
  let X : N → E := fun x => β x • extChartAt I (χ 0) x
  have hX : ContMDiff I 𝓘(ℝ, E) ∞ X := β.contMDiff_smul (contMDiffOn_extChartAt (x := χ 0))
  have hσ0 : σ 0 = χ 0 := hσχ.self_of_nhds
  have hXσ : Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (X ∘ σ) 0) := by
    have h1 : X =ᶠ[𝓝 (χ 0)] extChartAt I (χ 0) := by
      filter_upwards [β.eventuallyEq_one] with x hx
      simp only [X, hx, Pi.one_apply, one_smul]
    rw [mfderiv_comp 0 (hX.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp)),
      hσχ.mfderiv_eq, hσ0, h1.mfderiv_eq]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp hd
  obtain ⟨S, P, g, hS, h0S, hP, h0P, hg, hgS⟩ :=
    Manifold.exists_local_factor_of_injective_mfderiv (hX.comp hσ) hq.contMDiff hXσ
  obtain ⟨c, -, hc⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (χ 0)).mem_iff.1
    (inter_mem hO ((hP.preimage hX.continuous).mem_nhds (by rwa [← hσ0])))
  refine ⟨fun x => c x • g (X x), ?_, ?_, fun a => ?_⟩
  · refine contMDiff_of_tsupport fun x hx => ?_
    have hx' : X x ∈ P := (hc (tsupport_smul_subset_left _ _ hx)).2
    exact c.contMDiffAt.smul ((hg.contDiffAt (hP.mem_nhds hx')).contMDiffAt.comp x (hX x))
  · exact (tsupport_smul_subset_left _ _).trans (hc.trans inter_subset_left)
  · have h0 : Tendsto (fun u : ℝ => u • a) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ a)
    have key : ∀ᶠ u : ℝ in 𝓝 0,
        c (χ (u • a)) • g (X (χ (u • a))) = q (u • a) ∧ χ (u • a) = σ (u • a) := by
      have h1 : ∀ᶠ z in 𝓝 (0 : V), c (σ z) = 1 :=
        hσ.continuous.continuousAt.eventually (by rw [hσ0]; exact c.eventuallyEq_one)
      filter_upwards [h0.eventually hσχ, h0.eventually h1, h0.eventually (hS.mem_nhds h0S)]
        with u hu hu1 huS
      rw [← hu, hu1, one_smul]
      exact ⟨(hgS _ huS).2, rfl⟩
    filter_upwards [key.eventually_nhds] with u hu
    refine ((hqd a u).congr_of_eventuallyEq (hu.mono fun u h => h.1)).congr_deriv ?_
    have h2 : (fun u : ℝ => χ (u • a)) =ᶠ[𝓝 u] σ ∘ fun u : ℝ => u • a := hu.mono fun u h => h.2
    have h3 : HasFDerivAt (fun u : ℝ => u • a) (ContinuousLinearMap.toSpanSingleton ℝ a) u := by
      simpa using ((hasDerivAt_id u).smul_const a).hasFDerivAt
    have h4 : (show E from mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => χ (u • a)) u (1 : ℝ)) =
        mfderiv 𝓘(ℝ, V) I σ (u • a) a := by
      rw [h2.mfderiv_eq, (HasMFDerivAt.comp u (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
        h3.hasMFDerivAt).mfderiv]
      exact congrArg (mfderiv 𝓘(ℝ, V) I σ (u • a)) (one_smul ℝ a)
    have h5 : ∀ x y : N, x = y → ∀ v w : E, v = w → α x ![v] = α y ![w] := by
      rintro x _ rfl v _ rfl
      rfl
    exact h5 _ _ h2.self_of_nhds.symm _ _ h4.symm

end ContactClass

/-
Integrability of the jumps of a function along the curves, for Stokes' theorem.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edge

/-!
# The boundary terms are linear in the form

## Main definitions

* `FurtherProofs.TautFoliation.arcIntegral c η s t`: the integral of `η` along an arc of `c`.

## Main results

* `FurtherProofs.TautFoliation.continuous_velocity`: a smooth one-form along a curve is a
  continuous function of the angle.
* `FurtherProofs.TautFoliation.intervalIntegrable_arcJump`: the jump across a curve of a function
  that is locally constant off the curves is integrable.
* `FurtherProofs.TautFoliation.sum_edgeIntegral_smul`: the boundary terms of the pieces of a form
  add up to those of the form.
-/

open MeasureTheory Set Filter Topology Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The integral of the one-form `η` along the arc of the closed curve `c` from the angle `s` to the
angle `t`. -/
def arcIntegral (c : Circle → S) (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ)
    (s t : ℝ) : ℝ :=
  ∫ θ in s..t, η (c (Circle.exp θ)) fun _ => velocity c (Circle.exp θ)

/-- A one-form along a closed curve has period `2π` in the angle. -/
theorem periodic_velocity (c : Circle → S)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) :
    Function.Periodic (fun θ : ℝ => η (c (Circle.exp θ)) fun _ => velocity c (Circle.exp θ))
      (2 * π) := fun θ =>
  congrArg (fun z : Circle => η (c z) fun _ => velocity c z)
    (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one])

variable [RiemannSurface S]

/-- A smooth one-form along a continuously differentiable closed curve is a continuous function of
the angle. -/
theorem continuous_velocity {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    Continuous fun θ : ℝ => η (c (Circle.exp θ)) fun _ => velocity c (Circle.exp θ) := by
  refine continuous_iff_continuousAt.2 fun θ₀ => ?_
  set p := c (Circle.exp θ₀) with hp
  have hcc : ContinuousAt (fun θ : ℝ => c (Circle.exp θ)) θ₀ := hc.continuous.continuousAt
  have hs : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have h1 : ContinuousAt (formInChartB 𝓘(ℝ, ℂ) p η) (chartAt ℂ p p) := by
    have h := (hη p).continuousOn
    simp only [mfld_simps] at h
    exact h.continuousAt ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  have h2 : ContinuousAt (fun θ : ℝ => formInChartB 𝓘(ℝ, ℂ) p η (chartAt ℂ p (c (Circle.exp θ))))
      θ₀ := ContinuousAt.comp_of_eq h1
    (((chartAt ℂ p).continuousAt hs).comp_of_eq hcc rfl) rfl
  have h3 : ContinuousAt (fun θ : ℝ => fun _ : Fin 1 => coordVelocity c p (Circle.exp θ)) θ₀ :=
    continuousAt_pi.2 fun _ => (continuousAt_coordVelocity hc hs).comp_of_eq
      Circle.exp.continuous.continuousAt rfl
  refine (h2.eval h3).congr ?_
  filter_upwards [hcc.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds hs)] with θ hθ
  have hx : (extChartAt 𝓘(ℝ, ℂ) p).symm (chartAt ℂ p (c (Circle.exp θ))) = c (Circle.exp θ) := by
    simpa only [mfld_simps] using (chartAt ℂ p).left_inv hθ
  have hv : tangentCoordChange 𝓘(ℝ, ℂ) p (c (Circle.exp θ)) (c (Circle.exp θ))
      (coordVelocity c p (Circle.exp θ)) = velocity c (Circle.exp θ) := by
    rw [tangentCoordChange_real hθ (mem_chart_source ℂ _), coordVelocity, tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  unfold formInChartB
  rw [hx]
  exact congrArg (η (c (Circle.exp θ))) (funext fun _ => hv)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The angles of finitely many points are countable. -/
theorem countable_angles {c : Circle → S} (hc : Function.Injective c) {P : Set S} (hP : P.Finite) :
    {θ : ℝ | c (Circle.exp θ) ∈ P}.Countable := by
  have h : {θ : ℝ | c (Circle.exp θ) ∈ P} = ⋃ s ∈ c ⁻¹' P, Circle.exp ⁻¹' {s} := by
    rw [biUnion_preimage_singleton]
    rfl
  rw [h]
  refine (hP.preimage hc.injOn).countable.biUnion fun a _ => ?_
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  exact (countable_range fun k : ℤ => t + k * (2 * π)).mono fun s hs =>
    (Circle.exp_eq_exp.1 hs).imp fun k h => h.symm

variable {ι : Type*} [Fintype ι] {g : ι → Circle → S}

/-- The jump across a curve of a function that is locally constant off the curves, and bounded
there, is integrable. -/
theorem intervalIntegrable_arcJump (hg : IsArrangement g) {f : S → ℤ}
    (hf : ∀ p ∉ ⋃ i, range (g i), ∀ᶠ z in 𝓝 p, f z = f p) {C : ℝ}
    (hC : ∀ p ∉ ⋃ i, range (g i), |(f p : ℝ)| ≤ C) (i : ι) (s t : ℝ) :
    IntervalIntegrable (fun θ => (arcJump f (g i) θ : ℝ)) volume s t := by
  set T : Set ℝ := {θ | g i (Circle.exp θ) ∈ crossPoints g} with hT
  have hTo : IsOpen Tᶜ := (hg.finite_crossPoints.isClosed.preimage
    ((hg.continuous i).comp Circle.exp.continuous)).isOpen_compl
  have hT0 : volume T = 0 :=
    (countable_angles (hg.injective i) hg.finite_crossPoints).measure_zero _
  have hcont : ContinuousOn (fun θ => (arcJump f (g i) θ : ℝ)) Tᶜ := fun θ hθ =>
    (continuousAt_const.congr (f := fun _ => (arcJump f (g i) θ : ℝ))
      ((hg.hasJump_arcJump hf i hθ).2.mono fun a h => by rw [h])).continuousWithinAt
  have hm : AEStronglyMeasurable (fun θ => (arcJump f (g i) θ : ℝ)) volume := by
    have h := hcont.aestronglyMeasurable hTo.measurableSet (μ := volume)
    rwa [Measure.restrict_eq_self_of_ae_mem] at h
    exact measure_eq_zero_iff_ae_notMem.1 hT0
  have hb : ∀ᵐ θ ∂volume, ‖(arcJump f (g i) θ : ℝ)‖ ≤ C + C := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with θ hθ
    obtain ⟨n, -, hn, hs⟩ := hg.exists_jump hf i hθ
    obtain ⟨ε, h1, h2, h3⟩ := (hn.self_of_nhds.and hs).exists
    rw [arcJump_eq hn.self_of_nhds, ← h1]
    push_cast
    exact (norm_sub_le _ _).trans (add_le_add (hC _ h2) (hC _ h3))
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) hm (ae_restrict_of_ae hb)

/-- The boundary terms of the pieces of a form add up to those of the form. -/
theorem sum_edgeIntegral_smul {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {f : S → ℤ}
    (hf : IntervalIntegrable (fun θ => (arcJump f c θ : ℝ)) volume 0 (2 * π))
    {ρ : ι → S → ℝ} (hρ : ∀ i, Continuous (ρ i)) (hsum : ∀ x, ∑ i, ρ i x = 1)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    ∑ i, edgeIntegral f c (fun x => ρ i x • η x) = edgeIntegral f c η := by
  have h1 : ∀ i, edgeIntegral f c (fun x => ρ i x • η x) = ∫ θ in (0 : ℝ)..2 * π,
      (arcJump f c θ : ℝ) * (ρ i (c (Circle.exp θ)) *
        η (c (Circle.exp θ)) fun _ => velocity c (Circle.exp θ)) := fun i => rfl
  simp only [h1]
  rw [← intervalIntegral.integral_finsetSum]
  · unfold edgeIntegral
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  · exact fun i _ => hf.mul_continuousOn
      (((hρ i).comp hc.continuous).mul (continuous_velocity hc hη)).continuousOn

end FurtherProofs.TautFoliation

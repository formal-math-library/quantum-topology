/-
Logarithmic forms along the image of a path under an inversion.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints

/-!
# The involution of a curve in exponential variables

## Main results

* `FurtherNotions.InversionForms.eq_of_isInversion`: the involution is unique.
* `FurtherNotions.InversionForms.formAlong_dlog_comp`: it changes the sign of `du`.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace FurtherNotions.InversionForms

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℂ} {σ σ' : X → X}

/-- Near a point a function factors through the chart. -/
theorem comp_eventuallyEq {T : Type*} [TopologicalSpace T] {γ : T → X} {t : T}
    (hc : ContinuousAt γ t) :
    f ∘ γ =ᶠ[𝓝 t] (f ∘ (chartAt ℂ (γ t)).symm) ∘ chartAt ℂ (γ t) ∘ γ := by
  filter_upwards [hc.eventually_mem
    ((chartAt ℂ (γ t)).open_source.mem_nhds (mem_chart_source ℂ (γ t)))] with s hs
  exact congrArg f ((chartAt ℂ (γ t)).left_inv hs).symm

/-- The composition with a function that is differentiable in the chart. -/
theorem differentiableAt_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {γ : 𝕜 → X} {t : 𝕜}
    (hf : DifferentiableAt ℂ (f ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)))
    (hc : ContinuousAt γ t) (hγ : DifferentiableAt 𝕜 (chartAt ℂ (γ t) ∘ γ) t) :
    DifferentiableAt 𝕜 (f ∘ γ) t :=
  ((hf.restrictScalars 𝕜).comp t hγ).congr_of_eventuallyEq (comp_eventuallyEq hc)

/-- In charts a holomorphic map is differentiable. -/
theorem differentiableAt_chart (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ) (q : X) :
    DifferentiableAt ℂ (chartAt ℂ (σ q) ∘ σ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) :=
  ((contMDiffAt_iff.1 (h q)).2.contDiffAt (by simp)).differentiableAt (by simp)

variable {γ : ℝ → X} {t : ℝ}

/-- The form `df / f` along a path is the logarithmic derivative of the values of `f`. -/
theorem formAlong_dlog
    (hf : DifferentiableAt ℂ (f ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)))
    (hc : ContinuousAt γ t) (hγ : DifferentiableAt ℝ (chartAt ℂ (γ t) ∘ γ) t) :
    formAlong (dlog f) γ t = logDeriv (f ∘ γ) t := by
  rw [(logDeriv_congr_nhds (comp_eventuallyEq hc)).eq_of_nhds,
    logDeriv_comp (g := chartAt ℂ (γ t) ∘ γ) hf hγ]
  rfl

variable [RiemannSurface X] {x ℓ : X → ℂ}

/-- The involution is unique if the functions separate all but finitely many points. -/
theorem eq_of_isInversion (hx : ∃ s : Set X, s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ)
    (h : IsInversion x ℓ σ) (h' : IsInversion x ℓ σ') : σ' = σ := by
  obtain ⟨s, hs, hi⟩ := hx
  have : T2Space X := inferInstance
  refine h'.contMDiff.continuous.ext_on (StableMappingClass.Moduli.dense_compl_of_finite
    ((hs.preimage h.involutive.injective.injOn).union (hs.preimage h'.involutive.injective.injOn)))
    h.contMDiff.continuous fun p hp => hi (fun h0 => hp (Or.inr h0)) (fun h0 => hp (Or.inl h0)) ?_
  exact Prod.ext ((h'.map_x p).trans (h.map_x p).symm) ((h'.map_ℓ p).trans (h.map_ℓ p).symm)

/-- Along the image of a path under the involution the form `dx / x` changes its sign. -/
theorem formAlong_dlog_comp (h : IsInversion x ℓ σ) (hx : DifferentiableAt ℂ
      (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t))) (h0 : x (γ t) ≠ 0)
    (hc : ContinuousAt γ t) (hγ : DifferentiableAt ℝ (chartAt ℂ (γ t) ∘ γ) t) :
    formAlong (dlog x) (σ ∘ γ) t = -formAlong (dlog x) γ t := by
  have hσc : ∀ q, ContinuousAt σ q := fun q => h.contMDiff.continuous.continuousAt
  have h1 : x ∘ σ ∘ γ = fun s => (x ∘ γ) s ^ (-1 : ℤ) := funext fun s => by
    rw [zpow_neg_one]
    exact h.map_x _
  rw [formAlong_dlog hx hc hγ, formAlong_dlog _ ((hσc _).comp hc)
    (differentiableAt_comp (f := chartAt ℂ (σ (γ t)) ∘ σ) (differentiableAt_chart h.contMDiff _) hc
      hγ), h1, logDeriv_fun_zpow (differentiableAt_comp hx hc hγ)]
  · simp
  have h2 : (chartAt ℂ (σ (γ t))).symm (chartAt ℂ (σ (γ t)) (σ (γ t))) = σ (γ t) :=
    (chartAt ℂ (σ (γ t))).left_inv (mem_chart_source ℂ _)
  have h3 : σ (σ (γ t)) = γ t := h.involutive _
  have h4 : x ∘ (chartAt ℂ (σ (γ t))).symm =
      fun z => (x ∘ σ ∘ (chartAt ℂ (σ (γ t))).symm) z ^ (-1 : ℤ) := funext fun s => by
    rw [zpow_neg_one]
    exact ((congrArg _ (h.map_x _)).trans (inv_inv _)).symm
  have h5 := differentiableAt_chart h.contMDiff (σ (γ t))
  show DifferentiableAt ℂ (x ∘ (chartAt ℂ (σ (γ t))).symm) (chartAt ℂ (σ (γ t)) (σ (γ t)))
  rw [h4]
  refine DifferentiableAt.zpow (differentiableAt_comp ?_ ((hσc _).comp ?_) ?_) (Or.inl ?_)
  · simpa only [Function.comp_apply, h2, h3] using hx
  · exact (chartAt ℂ (σ (γ t))).continuousAt_symm (mem_chart_target ℂ _)
  · simpa only [Function.comp_apply, h2, h3] using h5
  · simpa only [Function.comp_apply, h2, h3] using h0

end FurtherNotions.InversionForms

end

/-
Closed curves of a Riemann surface embedded in a manifold, as smoothly embedded circles.
-/
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Regular curves on an embedded Riemann surface

Let `ι` be a smooth map with injective derivative of a Riemann surface `S` into a manifold `M`
without boundary and `a` a closed curve of `S`.  The composite `ι ∘ a`, if it is injective, is a
smoothly embedded circle of `M` exactly when `a` is smooth and has a non-zero velocity, read in
the chart at its point, at every parameter.

## Main results

* `HeegaardFloer.SmoothEmbedding.isSmoothEmbedding_comp_circle`: a regular closed curve of the
  surface gives a smoothly embedded circle of the manifold.
* `HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp`:
  conversely, a smoothly embedded circle on the surface comes from a regular closed curve.
-/

open scoped Manifold ContDiff Topology
open Function

namespace HeegaardFloer

namespace SmoothEmbedding

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- If the velocity of a closed curve of a Riemann surface, in the chart at its point, is zero,
then so is the derivative of the curve `θ ↦ c (exp (i θ))` there. -/
theorem mfderiv_eq_zero_of_deriv_chartAt_eq_zero {c : Circle → S} {θ₀ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (Circle.exp θ)) θ₀)
    (h : deriv (fun θ : ℝ => chartAt ℂ (c (Circle.exp θ₀))
      (c (Circle.exp θ₀ * Circle.exp θ))) 0 = 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (Circle.exp θ)) θ₀ = 0 := by
  have h1 : (fun θ : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp θ₀ * Circle.exp θ))) =
      fun θ : ℝ => (fun t : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp t))) (θ₀ + θ) :=
    funext fun θ => congrArg (fun u => chartAt ℂ (c (Circle.exp θ₀)) (c u))
      (Circle.exp_add θ₀ θ).symm
  rw [h1, deriv_comp_const_add
    (fun t : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp t))) θ₀ 0, add_zero] at h
  have h2 : fderiv ℝ (fun t : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp t))) θ₀ = 0 := by
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv, h]
    rfl
  rw [hc.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, id]
  exact h2

/-- A smooth closed curve of nowhere vanishing velocity on a Riemann surface, whose composite
with a smooth map of injective derivative into a manifold is injective, gives a smoothly
embedded circle of the manifold. -/
theorem isSmoothEmbedding_comp_circle [T2Space M] {ι : S → M} {a : Circle → S}
    {α : Circle → M} (hι : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ι)
    (hι' : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι x)) (hα : ∀ s, ι (a s) = α s)
    (hinj : Injective α) (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ))
    (hv : ∀ s, deriv (fun θ : ℝ => chartAt ℂ (a s) (a (s * Circle.exp θ))) 0 ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ α := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun θ : ℝ => α (Circle.exp θ) := by
    have h := hι.comp ha
    rwa [show (ι ∘ fun θ : ℝ => a (Circle.exp θ)) = fun θ : ℝ => α (Circle.exp θ) from
      funext fun θ => hα _] at h
  have h := Manifold.isSmoothEmbedding_circleDescent (γ := α ∘ Circle.exp) (by simp) hγ
    (Circle.periodic_exp.comp α) (fun θ => ?_) fun s t hst => ?_
  · rwa [Manifold.circleDescent_comp_exp] at h
  · have h1 := mfderiv_comp_ne_zero_of_injective (f := ι)
      (γ := fun θ : ℝ => a (Circle.exp θ)) ((hι _).mdifferentiableAt (by simp))
      ((ha θ).mdifferentiableAt (by simp)) (hι' _) fun h0 =>
        hv _ (deriv_chartAt_eq_zero_of_mfderiv_eq_zero ((ha θ).mdifferentiableAt (by simp)) h0)
    rwa [show (ι ∘ fun θ : ℝ => a (Circle.exp θ)) = α ∘ Circle.exp from
      funext fun θ => hα _] at h1
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hinj hst)
    exact ⟨m, by linarith⟩

/-- A closed curve of a Riemann surface whose composite with a smooth embedding of the surface is
a smoothly embedded circle is smooth and has non-zero velocity at every parameter. -/
theorem contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {ι : S → M} {a : Circle → S} {α : Circle → M} (hemb : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ι)
    (hι' : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι x)) (hα : ∀ s, ι (a s) = α s)
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ α) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a (Circle.exp θ)) ∧
      ∀ s, deriv (fun θ : ℝ => chartAt ℂ (a s) (a (s * Circle.exp θ))) 0 ≠ 0 := by
  obtain ⟨hγ, -, hd, -⟩ := h.comp_circleExp (by simp)
  have hcomp : (ι ∘ fun θ : ℝ => a (Circle.exp θ)) = α ∘ Circle.exp := funext fun θ => hα _
  have hcont : Continuous fun θ : ℝ => a (Circle.exp θ) :=
    hemb.continuous_iff.2 (hcomp ▸ hγ.continuous)
  have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ) :=
    (ContMDiff.iff_comp_isImmersion
      (Manifold.isImmersion_of_injective_mfderiv (by simp) hι hι')).2 ⟨hcont, hcomp ▸ hγ⟩
  refine ⟨ha, fun s h0 => ?_⟩
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = s := ⟨_, Circle.exp_arg s⟩
  refine hd θ ?_
  rw [← hcomp, mfderiv_comp θ ((hι _).mdifferentiableAt (by simp))
    ((ha θ).mdifferentiableAt (by simp)),
    mfderiv_eq_zero_of_deriv_chartAt_eq_zero ((ha θ).mdifferentiableAt (by simp)) h0]
  exact ContinuousLinearMap.comp_zero _

end SmoothEmbedding

end HeegaardFloer

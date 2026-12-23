import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published3.Surface.Multicurve

/-!
# Families of closed curves on a Riemann surface

In Heegaard Floer theory a family of disjoint closed curves on a Riemann surface is given by simple,
continuously differentiable curves with velocities that do not vanish.  These are the multicurves of
class `C^1` of the surface.
-/

open scoped Manifold ContDiff

namespace Published3.Links.CurveFamily

open HeegaardFloer HeegaardFloer.CurveFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The velocity of a closed curve vanishes exactly where its differential along the line does. -/
theorem mfderiv_eq_zero_iff {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (c ∘ Circle.exp)) (θ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) θ = 0 ↔ velocity c (Circle.exp θ) = 0 := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) θ =
      ContinuousLinearMap.toSpanSingleton ℝ (velocity c (Circle.exp θ)) :=
    (Manifold.mfderiv_eq_fderiv_chart (hc.mdifferentiableAt one_ne_zero)).trans
      (hasDerivAt_velocity hc θ).hasFDerivAt.fderiv
  rw [h]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h1 : (1 : ℝ) • velocity c (Circle.exp θ) = 0 :=
      congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) h0
    rwa [one_smul] at h1
  · rw [h0]
    exact ContinuousLinearMap.toSpanSingleton_zero ℝ

/-- **The families of curves are the multicurves** of class `C^1` of the surface. -/
theorem isCurveFamily_iff {d : ℕ} (c : Fin d → Circle → S) :
    IsCurveFamily c ↔ IsMulticurve 1 𝓘(ℝ, ℂ) c := by
  constructor
  · intro h
    refine ⟨fun k => ?_, h.disjoint⟩
    have := Manifold.isSmoothEmbedding_circleDescent one_ne_zero (h.contMDiff k)
      (Circle.periodic_exp.comp (c k)) (fun t => ?_) fun s t hst => ?_
    · exact Manifold.circleDescent_comp_exp (c k) ▸ this
    · exact (mfderiv_eq_zero_iff (h.contMDiff k) t).not.2 (h.velocity_ne_zero k _)
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.injective k hst)
      exact ⟨m, by linarith⟩
  · intro h
    have key := fun k => Manifold.IsSmoothEmbedding.comp_circleExp one_ne_zero (h.1 k)
    refine ⟨fun k => (h.1 k).isEmbedding.injective, h.2, fun k => (key k).1, fun k s => ?_⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact (mfderiv_eq_zero_iff (key k).1 θ).not.1 ((key k).2.2.1 θ)

end Published3.Links.CurveFamily

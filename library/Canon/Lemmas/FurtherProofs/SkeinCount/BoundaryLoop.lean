/-
Curves along the boundary of a surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Curves along the boundary of a surface

## Main results

* `SkeinCount.mfderiv_eq_boundarySpeed_smul`: the velocity of a curve in the boundary.
* `SkeinCount.mfderiv_of_boundaryLoop`: the velocity of its image under a map of the surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinCount

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A curve in the boundary moves along it with its speed. -/
theorem mfderiv_eq_boundarySpeed_smul {γ : ℝ → S} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) (hb : γ t ∈ (𝓡∂ 2).boundary S) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) =
      BorderedRiemannSurface.boundarySpeed γ univ t • EuclideanSpace.single 1 (1 : ℝ) := by
  have hz := Manifold.mfderiv_apply_zero_eq_zero hγ BoundarylessManifold.isInteriorPoint hb (1 : ℝ)
  have hd : DifferentiableAt ℝ (extChartAt (𝓡∂ 2) (γ t) ∘ γ) t := by
    have h := ((mdifferentiableAt_iff _ _).1 hγ).2
    rwa [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) = deriv (extChartAt (𝓡∂ 2) (γ t) ∘ γ) t := by
    rw [hγ.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := extChartAt (𝓡∂ 2) (γ t) ∘ γ)
  have h1 : BorderedRiemannSurface.boundarySpeed γ univ t =
      @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) 1 := by
    have h := ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ, hm]
    exact h
  rw [h1]
  show @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) = _
  ext k
  fin_cases k
  · simpa using hz
  · simp

/-- A smooth curve of three-space in an open subset is a smooth curve of the subset. -/
theorem hasMFDerivAt_opens {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {c : ℝ → U}
    {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hc : HasDerivAt (fun t => (c t : EuclideanSpace ℝ (Fin 3))) w t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) c t (ContinuousLinearMap.toSpanSingleton ℝ w) := by
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc.continuousAt, ?_⟩
  exact hc.hasFDerivAt.hasFDerivWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {i : U → X} {u : S → X}

/-- A curve in an open subset of three-space with the same image as a curve in the boundary follows
the boundary of the surface. -/
theorem mfderiv_of_boundaryLoop (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i)
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u) {γ : ℝ → S} (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 2) γ)
    (hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary S) {c : ℝ → U}
    (hc : Differentiable ℝ fun t => (c t : EuclideanSpace ℝ (Fin 3))) (h : ∀ t, i (c t) = u (γ t))
    (t : ℝ) :
    (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (c t)
        (deriv (fun t => (c t : EuclideanSpace ℝ (Fin 3))) t)) =
      BorderedRiemannSurface.boundarySpeed γ univ t •
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ t) (EuclideanSpace.single 1 (1 : ℝ))) := by
  have h1 := (hi (c t)).hasMFDerivAt.comp t (hasMFDerivAt_opens (hc t).hasDerivAt)
  have h2 := (hu (γ t)).hasMFDerivAt.comp t (hγ t).hasMFDerivAt
  rw [show i ∘ c = u ∘ γ from funext h] at h1
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  have h4 := congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ t))
    (mfderiv_eq_boundarySpeed_smul (hγ t) (hb t))
  have h5 : mfderiv (𝓡 3) 𝓘(ℝ, E) i (c t) ((1 : ℝ) •
      deriv (fun t => (c t : EuclideanSpace ℝ (Fin 3))) t) = _ :=
    h3.trans (h4.trans (map_smul _ _ _))
  rwa [one_smul] at h5

end SkeinCount

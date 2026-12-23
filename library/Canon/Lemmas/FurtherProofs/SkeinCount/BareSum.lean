/-
Disjoint unions of bare maps, and their areas.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# Disjoint unions of bare maps

* `SkeinCount.BareMap.sum`: the disjoint union of two bare maps.
* `SkeinCount.integral_pullback_sumElim`: areas add up.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- The disjoint union of two bare maps. -/
def BareMap.sum {X : Type} [TopologicalSpace X] {L : Set X} (u v : BareMap L) : BareMap L where
  carrier := u.carrier ⊕ v.carrier
  toFun := Sum.elim u.toFun v.toFun
  continuous_toFun := u.continuous_toFun.sumElim v.continuous_toFun
  mapsTo_boundary := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [u.mapsTo_boundary hp, v.mapsTo_boundary hp]
  isBare := by
    rintro (p | p)
    · obtain ⟨q, hq, h⟩ := u.isBare p
      exact ⟨.inl q, continuous_inl.image_connectedComponent_subset p ⟨q, hq, rfl⟩, h⟩
    · obtain ⟨q, hq, h⟩ := v.isBare p
      exact ⟨.inr q, continuous_inr.image_connectedComponent_subset p ⟨q, hq, rfl⟩, h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] [CompactSpace T]

/-- The area of a disjoint union is the sum of the areas. -/
theorem integral_pullback_sumElim {τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm 𝓘(ℝ, E) τ) {u : S → X} {v : T → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) :
    Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation (S ⊕ T))
        (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) (Sum.elim u v) τ) =
      Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
          (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u τ) +
        Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation T)
          (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v τ) := by
  have h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (Sum.elim u v) := hu.sumElim hv
  have hd := h.mdifferentiable (by simp)
  have h1 := Manifold.integral_sum_pullback (BorderedRiemannSurface.orientation S)
    (BorderedRiemannSurface.orientation T)
    (Manifold.IsSmoothForm.continuousInCharts _ (hτ.pullback h))
  rw [← Manifold.pullback_comp hd (ContMDiff.inl.mdifferentiable one_ne_zero),
    ← Manifold.pullback_comp hd (ContMDiff.inr.mdifferentiable one_ne_zero)] at h1
  rw [orientation_sum]
  exact h1

end SkeinCount

import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.Manifold.LocalDegreeOne
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy.Orientation
import Canon.Published2.Manifold.LocalDegree

/-!
# Positively embedded plane domains

The proofs on isotopies of surfaces call a map of the plane to an oriented surface positive at a
point when its chart expression there has local degree one on all small circles.  For maps that are
continuous near the point this is the official notion of preserving orientation at the point,
`Published2.LocalDegree.PreservesOrientationAt`, for the plane with its standard orientation.

## Main results

* `Published2.Links.PositiveEmbedding.preservesOrientationAt_iff`: for all maps, the official notion
  is that of the proofs together with continuity near the point.
* `Published2.Links.PositiveEmbedding.positivelyEmbeds_iff`: the two notions agree for maps that are
  continuous near the point.
-/

open Filter Module Topology
open scoped Manifold

namespace Published2.Links.PositiveEmbedding

open Published2.LocalDegree (PreservesOrientationAt)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {γ : EuclideanSpace ℝ (Fin 2) → M} {p : EuclideanSpace ℝ (Fin 2)}

/-- A map of the plane to a surface that is continuous at a point is continuous near the point
exactly when its expression in the chart there, followed by a linear isomorphism, is. -/
theorem eventually_continuousAt_iff (hp : ContinuousAt γ p)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (∀ᶠ v in 𝓝 p, ContinuousAt γ v) ↔
      ∀ᶠ v in 𝓝 p, ContinuousAt (fun v => L (extChartAt (𝓡∂ 2) (γ p) (γ v))) v := by
  set ψ := extChartAt (𝓡∂ 2) (γ p)
  have hψ : ∀ᶠ v in 𝓝 p, γ v ∈ ψ.source :=
    hp.preimage_mem_nhds (extChartAt_source_mem_nhds (γ p))
  constructor
  · intro h
    filter_upwards [h, hψ] with v hv hvψ
    exact L.continuous.continuousAt.comp (ContinuousAt.comp (g := ψ)
      (continuousAt_extChartAt' (by simpa [ψ] using hvψ)) hv)
  · intro h
    filter_upwards [h, eventually_eventually_nhds.2 hψ] with v hv hvψ
    have h1 : ContinuousAt (fun w => ψ.symm (L.symm (L (ψ (γ w))))) v := by
      refine ContinuousAt.comp (g := ψ.symm) ?_ (L.symm.continuous.continuousAt.comp hv)
      rw [L.symm_apply_apply]
      exact continuousAt_extChartAt_symm' hvψ.self_of_nhds
    refine h1.congr ?_
    filter_upwards [hvψ] with w hw
    rw [L.symm_apply_apply, ψ.left_inv hw]

variable [IsManifold (𝓡∂ 2) 1 M]

/-- For all maps of the plane to an oriented surface, possibly with boundary: the map preserves
orientation at a point in the official sense exactly when it is positive there in the sense of the
proofs and continuous near the point. -/
theorem preservesOrientationAt_iff (o : Manifold.Orientation (𝓡∂ 2) M) :
    PreservesOrientationAt (Manifold.Orientation.euclidean 2) o γ p ↔
      (∀ᶠ v in 𝓝 p, ContinuousAt γ v) ∧ Canon.PositivelyEmbeds o.toOther γ p := by
  have hstd : (Manifold.Orientation.euclidean 2).toFun p = Canon.euclideanOrientation 2 :=
    congrArg (fun o : Canon.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) => o.orient p)
      (Manifold.Orientation.toOther_euclidean 2)
  constructor
  · rintro ⟨-, hx, A, hA, hg⟩
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (show EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from A).toContinuousLinearEquiv
    obtain ⟨hc, hd⟩ := LocalDegree.isOrientationPreservingAt_iff.1 hg
    exact ⟨(eventually_continuousAt_iff hx L.symm).2 hc, L,
      (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).2
        ⟨A, fun v => rfl, by rw [← hstd]; exact hA⟩, hd⟩
  · rintro ⟨hf, L, hL, hd⟩
    obtain ⟨e, he, heo⟩ := (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).1 hL
    have hx := hf.self_of_nhds
    refine ⟨BoundarylessManifold.isInteriorPoint, hx, e, by rw [hstd]; exact heo,
      LocalDegree.isOrientationPreservingAt_iff.2 ?_⟩
    have hsymm : ∀ v, e.symm v = L.symm v := fun v =>
      e.symm_apply_eq.2 ((he _).trans (L.apply_symm_apply v)).symm
    have hg : (fun v => e.symm (writtenInExtChartAt (𝓡 2) (𝓡∂ 2) p γ v)) =
        fun v => L.symm (extChartAt (𝓡∂ 2) (γ p) (γ v)) :=
      funext fun v => hsymm _
    exact hg ▸ ⟨(eventually_continuousAt_iff hx L.symm).1 hf, hd⟩

/-- For maps of the plane to an oriented surface that are continuous near a point, being positive at
the point in the sense of the proofs is preserving orientation there in the official sense. -/
theorem positivelyEmbeds_iff (o : Manifold.Orientation (𝓡∂ 2) M)
    (hγ : ∀ᶠ v in 𝓝 p, ContinuousAt γ v) :
    Canon.PositivelyEmbeds o.toOther γ p ↔
      PreservesOrientationAt (Manifold.Orientation.euclidean 2) o γ p := by
  rw [preservesOrientationAt_iff, and_iff_right hγ]

end Published2.Links.PositiveEmbedding

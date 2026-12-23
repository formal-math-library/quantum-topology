import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.Manifold.LocalDegreeOne
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Published2.Manifold.LocalDegree

/-!
# Continuous maps that preserve orientation at a point

`Canon.IsTopologicallyOrientationPreservingAt` reads the local degree of a map of oriented manifolds
at a point on all small spheres in charts; `Published2.LocalDegree.PreservesOrientationAt` reads it
on a punctured ball in charts.  The second asks for continuity near the point besides, so the two
agree for continuous maps.

## Main results

* `Published2.Links.LocalDegree.preservesOrientationAt_iff`: for all maps, the official notion is
  that of the proofs together with continuity near the point.
* `Published2.Links.LocalDegree.isTopologicallyOrientationPreservingAt_iff`: the two notions agree
  for maps that are continuous near the point.
-/

open Filter Module Topology
open scoped Manifold

namespace Published2.Links.LocalDegree

open Published2.LocalDegree (PreservesOrientationAt)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- A map of manifolds is continuous near a point exactly when it is continuous at the point and its
expression in the charts there, followed by a linear isomorphism, is continuous near the point. -/
theorem eventually_continuousAt_iff {f : M → N} {x : M} (hx : ContinuousAt f x)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ y in 𝓝 x, ContinuousAt f y) ↔ ∀ᶠ v in 𝓝 (extChartAt (𝓡 n) x x),
      ContinuousAt (fun v => L (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v)))) v := by
  set φ := extChartAt (𝓡 n) x
  set ψ := extChartAt (𝓡 n) (f x)
  have hψ : ∀ᶠ y in 𝓝 x, f y ∈ ψ.source :=
    hx.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  constructor
  · intro h
    have hs : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡 n) x).tendsto
      rwa [extChartAt_to_inv] at h
    filter_upwards [hs.eventually (h.and hψ), extChartAt_target_mem_nhds (I := 𝓡 n) x] with v hv hvt
    exact L.continuous.continuousAt.comp (ContinuousAt.comp (g := ψ)
      (continuousAt_extChartAt' (by simpa [ψ] using hv.2))
      (hv.1.comp (continuousAt_extChartAt_symm'' hvt)))
  · intro h
    filter_upwards [(continuousAt_extChartAt (I := 𝓡 n) x).eventually h,
      eventually_eventually_nhds.2 hψ, eventually_eventually_nhds.2
        (extChartAt_source_mem_nhds (I := 𝓡 n) x)] with y hy hyψ hyφ
    have hyφ' : y ∈ φ.source := hyφ.self_of_nhds
    have h1 : ContinuousAt (fun z => ψ.symm (L.symm (L (ψ (f (φ.symm (φ z))))))) y := by
      refine ContinuousAt.comp (g := ψ.symm) ?_ (L.symm.continuous.continuousAt.comp
        (ContinuousAt.comp (f := φ) hy (continuousAt_extChartAt' ?_)))
      · rw [φ.left_inv hyφ', L.symm_apply_apply]
        exact continuousAt_extChartAt_symm' hyψ.self_of_nhds
      · simpa only [φ, extChartAt_source] using hyφ'
    refine h1.congr ?_
    filter_upwards [hyψ, hyφ] with z hz hz'
    rw [φ.left_inv hz', L.symm_apply_apply, ψ.left_inv hz]

variable [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 N]

/-- For all maps of oriented manifolds without boundary: the map preserves orientation at a point
in the official sense exactly when it does so in the sense of the proofs and is continuous near the
point. -/
theorem preservesOrientationAt_iff (o : Canon.ManifoldOrientation (𝓡 n) M)
    (o' : Canon.ManifoldOrientation (𝓡 n) N) (f : M → N) (x : M) :
    PreservesOrientationAt (Manifold.Orientation.ofOther o) (Manifold.Orientation.ofOther o') f x ↔
      (∀ᶠ y in 𝓝 x, ContinuousAt f y) ∧ Canon.IsTopologicallyOrientationPreservingAt o o' f x := by
  constructor
  · rintro ⟨-, hx, A, hA, hg⟩
    let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from A).toContinuousLinearEquiv
    obtain ⟨hc, hd⟩ := isOrientationPreservingAt_iff.1 hg
    exact ⟨(eventually_continuousAt_iff hx L.symm).2 hc, L,
      (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).2 ⟨A, fun v => rfl, hA⟩, hd⟩
  · rintro ⟨hf, L, hL, hd⟩
    obtain ⟨e, he, heo⟩ := (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).1 hL
    have hx := hf.self_of_nhds
    refine ⟨BoundarylessManifold.isInteriorPoint, hx, e, heo, isOrientationPreservingAt_iff.2 ?_⟩
    have hsymm : ∀ v, e.symm v = L.symm v := fun v =>
      e.symm_apply_eq.2 ((he _).trans (L.apply_symm_apply v)).symm
    have hg : (fun v => e.symm (writtenInExtChartAt (𝓡 n) (𝓡 n) x f v)) =
        fun v => L.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v))) :=
      funext fun v => hsymm _
    exact hg ▸ ⟨(eventually_continuousAt_iff hx L.symm).1 hf, hd⟩

/-- For maps of oriented manifolds without boundary that are continuous near a point, preserving
orientation at the point in the sense of the proofs is preserving it there in the official sense. -/
theorem isTopologicallyOrientationPreservingAt_iff (o : Canon.ManifoldOrientation (𝓡 n) M)
    (o' : Canon.ManifoldOrientation (𝓡 n) N) {f : M → N} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    Canon.IsTopologicallyOrientationPreservingAt o o' f x ↔
      PreservesOrientationAt (Manifold.Orientation.ofOther o) (Manifold.Orientation.ofOther o')
        f x := by
  rw [preservesOrientationAt_iff, and_iff_right hf]

end Published2.Links.LocalDegree

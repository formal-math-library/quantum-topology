import Canon.Lemmas.Port.Manifold.Chart.Degree
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.RibbonGraph.Surface.Diagram

/-!
# Oriented atlases of the ported lemmas

The ported lemmas call a set of charts `𝒜` with values in a Euclidean space oriented, in
`Port.ChangesPreserveOrientation 𝒜`, when all changes of coordinates have local degree one. No
differentiability is asked. The official `RibbonGraphB.IsOrientedAtlas` is the case of the atlas of
a differentiable surface.

## Main results

* `Published3.Links.PortedAtlas.changesPreserveOrientation_iff_isOrientedAtlas`
-/

open Filter Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.PortedAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A point of the domain of a change of charts is the value of the first chart at a common point of
the domains of both. -/
private theorem mem_source_iff {M : Type} [TopologicalSpace M]
    {e e' : OpenPartialHomeomorph M (ℝ × ℝ)} {x : ℝ × ℝ} :
    x ∈ (e.symm ≫ₕ e').source ↔ x ∈ e.target ∧ e.symm x ∈ e'.source :=
  Iff.of_eq (congrArg (x ∈ ·) (OpenPartialHomeomorph.trans_source e.symm e'))

/-- The change of two charts of a differentiable surface is differentiable. -/
private theorem differentiableAt_change [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 M]
    {e e' : OpenPartialHomeomorph M (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) M)
    (he' : e' ∈ atlas (ℝ × ℝ) M) {x : ℝ × ℝ} (hx : x ∈ (e.symm ≫ₕ e').source) :
    DifferentiableAt ℝ (e.symm ≫ₕ e') x :=
  (((contMDiffOn_of_mem_contDiffGroupoid (n := 1) (I := 𝓘(ℝ, ℝ × ℝ))
    (HasGroupoid.compatible he he')).contDiffOn).contDiffAt
      ((e.symm ≫ₕ e').open_source.mem_nhds hx)).differentiableAt one_ne_zero

/-- The determinant of the derivative of a change of charts is not zero: the change back is the
inverse. -/
private theorem det_fderiv_change_ne_zero [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 M]
    {e e' : OpenPartialHomeomorph M (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) M)
    (he' : e' ∈ atlas (ℝ × ℝ) M) {x : ℝ × ℝ} (hx : x ∈ (e.symm ≫ₕ e').source) :
    (fderiv ℝ (e.symm ≫ₕ e') x).det ≠ 0 := by
  have hback : ∀ z ∈ (e.symm ≫ₕ e').source, e (e'.symm (e' (e.symm z))) = z := fun z hz => by
    obtain ⟨h, h'⟩ := mem_source_iff.1 hz
    rw [e'.left_inv h', e.right_inv h]
  obtain ⟨h, h'⟩ := mem_source_iff.1 hx
  have hy : (e.symm ≫ₕ e') x ∈ (e'.symm ≫ₕ e).source :=
    mem_source_iff.2 ⟨e'.map_source h', by
      show e'.symm (e' (e.symm x)) ∈ e.source
      rw [e'.left_inv h']
      exact e.map_target h⟩
  have h1 := ((differentiableAt_change he' he hy).hasFDerivAt.comp x
    (differentiableAt_change he he' hx).hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq
        (eventually_of_mem ((e.symm ≫ₕ e').open_source.mem_nhds hx) hback))
  have h2 := congrArg ContinuousLinearMap.det h1
  intro h0
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, h0, mul_zero] at h2
  exact zero_ne_one (h2.trans LinearMap.det_id)

/-- Read in the Euclidean plane, a change of charts has local degree one exactly when the
determinant of its derivative is positive. -/
private theorem isOrientationPreservingAt_change_iff [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 M]
    (K : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) {e e' : OpenPartialHomeomorph M (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) M) (he' : e' ∈ atlas (ℝ × ℝ) M) {x : ℝ × ℝ}
    (hx : x ∈ (e.symm ≫ₕ e').source) :
    Port.IsOrientationPreservingAt (K ∘ (e.symm ≫ₕ e') ∘ K.symm) (K x) ↔
      0 < (fderiv ℝ (e.symm ≫ₕ e') x).det := by
  let D := (fderiv ℝ (e.symm ≫ₕ e') x).toContinuousLinearEquivOfDetNeZero
    (det_fderiv_change_ne_zero he he' hx)
  have hD : HasFDerivAt (K ∘ (e.symm ≫ₕ e') ∘ K.symm)
      (((K.symm.trans D).trans K : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (K x) := by
    refine K.hasFDerivAt.comp (K x) (HasFDerivAt.comp (K x) ?_ K.symm.hasFDerivAt)
    rw [K.symm_apply_apply]
    exact (differentiableAt_change he he' hx).hasFDerivAt
  rw [Port.isOrientationPreservingAt_iff_det_pos hD ?_]
  · exact iff_of_eq (congrArg (0 < ·) (LinearMap.det_conj
      (fderiv ℝ (e.symm ≫ₕ e') x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) K.toLinearEquiv))
  · have hs : ∀ᶠ p in 𝓝 (K x), K.symm p ∈ (e.symm ≫ₕ e').source :=
      K.symm.continuous.continuousAt.preimage_mem_nhds
        (by rw [K.symm_apply_apply]; exact (e.symm ≫ₕ e').open_source.mem_nhds hx)
    filter_upwards [hs] with p hp
    exact K.continuous.continuousAt.comp
      (((e.symm ≫ₕ e').continuousAt hp).comp K.symm.continuous.continuousAt)

/-- **Oriented surfaces.** Let the charts of a differentiable surface take values in the Euclidean
plane through some linear isomorphism `K`. Their changes preserve orientation in the sense of the
ported lemmas exactly when the atlas of the surface is officially oriented. -/
theorem changesPreserveOrientation_iff_isOrientedAtlas [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 M]
    (K : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Port.ChangesPreserveOrientation (m := 1)
      ((fun e : OpenPartialHomeomorph M (ℝ × ℝ) => e.transHomeomorph K.toHomeomorph) ''
        atlas (ℝ × ℝ) M) ↔ RibbonGraphB.IsOrientedAtlas M := by
  constructor
  · intro h
    refine ⟨fun e he e' he' x hx => ?_⟩
    rw [← isOrientationPreservingAt_change_iff K he he' hx]
    obtain ⟨h1, h2⟩ := mem_source_iff.1 hx
    have h3 := h _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ (e.symm x) ⟨e.map_target h1, h2⟩
    have h4 : (e.transHomeomorph K.toHomeomorph) (e.symm x) = K x := congrArg K (e.right_inv h1)
    rwa [h4] at h3
  · rintro ⟨h⟩ _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ p ⟨hp, hp'⟩
    have hx : e p ∈ (e.symm ≫ₕ e').source :=
      mem_source_iff.2 ⟨e.map_source hp, by rwa [e.left_inv hp]⟩
    exact (isOrientationPreservingAt_change_iff K he he' hx).2 (h e he e' he' _ hx)

end Published3.Links.PortedAtlas

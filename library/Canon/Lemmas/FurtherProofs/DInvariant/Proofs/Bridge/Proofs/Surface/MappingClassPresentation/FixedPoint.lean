import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.LocalConjugate

/-!
# Orientation of a homeomorphism of a surface at a fixed point

An orientation-preserving homeomorphism has local degree one in every plane embedded at a fixed
point, so off that point it deforms the unit circle of the plane to itself.

## Main results

* `FurtherProofs.DInvariant.Manifold.Orientation.HomeomorphPreserves.otherPreservingAt_of_fixed`
-/

open Set Filter Topology Metric Module

open scoped Manifold unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Manifold.Orientation

open _root_.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {o : Manifold.Orientation (𝓡 n) M}

/-- An orientation-preserving homeomorphism has local degree one at a fixed point, read in any
embedding of the model space. -/
theorem HomeomorphPreserves.otherPreservingAt_of_fixed {f : M ≃ₜ M}
    (h : o.HomeomorphPreserves o f) {e : EuclideanSpace ℝ (Fin n) → M} (he : IsOpenEmbedding e)
    {p : EuclideanSpace ℝ (Fin n)} (hp : f (e p) = e p) :
    Canon.IsOrientationPreservingAt
      (fun v => (he.toOpenPartialHomeomorph e).symm (f (e v))) p := by
  set y := e p
  set c := chartAt (EuclideanSpace ℝ (Fin n)) y
  obtain ⟨L, hL, hdeg⟩ :=
    ((o.homeomorphPreserves_toOther_iff o f).2 h).at (x := y)
  -- the chart at the image point is the chart at the point
  have key : ∀ z, z = y → Canon.PreservesOrientation L.toLinearEquiv.toLinearMap (o.toOther.orient y)
      (o.toOther.orient z) → Canon.IsOrientationPreservingAt
        (fun v => L.symm (extChartAt (𝓡 n) z (f ((extChartAt (𝓡 n) y).symm v))))
        (extChartAt (𝓡 n) y y) →
      0 < LinearMap.det (L.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ∧
        Canon.IsOrientationPreservingAt (fun v => L.symm (c (f (c.symm v)))) (c y) := by
    rintro z rfl hpres hd
    obtain ⟨A, hA, hAo⟩ := (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).1 hpres
    refine ⟨?_, ?_⟩
    · have hAL : A = L.toLinearEquiv := LinearEquiv.ext fun v => hA v
      subst hAL
      let u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := o.toFun y
      exact (_root_.Orientation.map_eq_iff_det_pos u L.toLinearEquiv (Fintype.card_fin _)).1
        ((Orientation.reindex_finCongr_self _ _).symm.trans hAo)
    · simpa [extChartAt_coe, extChartAt_coe_symm] using hd
  obtain ⟨hdet, hd⟩ := key (f y) hp hL hdeg
  obtain ⟨V, hV, hVo, hVc, hVi, hVs⟩ := Canon.eventually_chartExpression (f := (f : M → M))
    isOpen_univ (mem_univ y) f.continuous.continuousOn f.injective.injOn L
  set g := fun v => c (f (c.symm v))
  have hg0 : g (c y) = c y := by simp [g, c, hp]
  have hLg : ∀ v ∈ V, L.symm (g v) = L.symm (chartAt (EuclideanSpace ℝ (Fin n)) (f y)
      (f (c.symm v))) := fun v _ => by rw [hp]
  have hVgc : ContinuousOn g V :=
    (L.continuous.comp_continuousOn (hVc.congr hLg)).congr fun v _ => (L.apply_symm_apply _).symm
  have hVgi : InjOn g V := fun v hv w hw hvw => hVi hv hw (by
    show L.symm _ = L.symm _
    rw [← hLg v hv, ← hLg w hw, hvw])
  have hgd : Canon.IsOrientationPreservingAt g (c y) := by
    have hLd : Canon.IsOrientationPreservingAt L ((fun v => L.symm (g v)) (c y)) :=
      (Canon.isOrientationPreservingAt_linear_iff L _).2 hdet
    have := Canon.IsOrientationPreservingAt.comp (f := fun v => L.symm (g v)) (g := L) hLd hd
      (L.symm.continuous.continuousAt.comp (hVgc.continuousAt hV))
      (Eventually.of_forall fun _ => L.continuous.continuousAt)
      (eventually_mem_nhdsWithin.mono fun v hv hvw => hv (L.injective hvw))
    rw [Canon.isOrientationPreservingAt_iff] at this ⊢
    exact this.congr (Eventually.of_forall fun v => L.apply_symm_apply (g v))
  set E := he.toOpenPartialHomeomorph e
  set τ := c.symm.trans E.symm
  have hcy : c.symm (c y) = y := c.left_inv (mem_chart_source _ y)
  have hsrc : c y ∈ τ.source := ⟨c.map_source (mem_chart_source _ y), by
    show c.symm (c y) ∈ E.target
    rw [hcy]
    exact E.map_source (mem_univ p)⟩
  have hτ : τ (c y) = p := by
    show E.symm (c.symm (c y)) = p
    rw [hcy]
    exact E.left_inv (mem_univ p)
  have hconj := SmallFacts.isOrientationPreservingAt_conj hsrc hgd hg0
    ((eventually_mem_set.2 hV).mono fun v hv => hVgc.continuousAt (hVo.mem_nhds hv))
    (by filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin]
          with v hv hne hvw using hne (hVgi hv (mem_of_mem_nhds hV) hvw))
  rw [hτ, Canon.isOrientationPreservingAt_iff] at hconj
  rw [Canon.isOrientationPreservingAt_iff]
  refine hconj.congr ?_
  have hs : c.source ∈ 𝓝 y := c.open_source.mem_nhds (mem_chart_source _ y)
  filter_upwards [he.continuous.continuousAt.preimage_mem_nhds hs,
    (f.continuous.comp he.continuous).continuousAt.preimage_mem_nhds
      (show c.source ∈ 𝓝 (f (e p)) by rwa [hp])] with v hv hfv
  show E.symm (c.symm (c (f (c.symm (c (E v)))))) = E.symm (f (e v))
  rw [show E v = e v from rfl, c.left_inv hv,
    c.left_inv (show f (e v) ∈ c.source from hfv)]

end FurtherProofs.DInvariant.Manifold.Orientation

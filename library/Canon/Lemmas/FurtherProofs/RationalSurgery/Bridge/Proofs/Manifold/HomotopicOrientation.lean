/-
Homotopic homeomorphisms of closed oriented manifolds preserve orientation alike.
-/
import Canon.Bridge.Proofs.Kuperberg.NodeOrientation
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.LocalDegreeTransport
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family

/-!
# Orientation and homotopy

A homeomorphism of connected oriented manifolds preserves the orientations or carries the one to
the opposite of the other, as it has local degree one or minus one at a point.  The pushed
fundamental cycles of homotopic homeomorphisms are homologous, so on closed manifolds homotopic
homeomorphisms preserve orientation alike.

## Main results

* `Canon.isTopologicallyOrientationPreserving_homeomorph_or_neg`
* `Canon.isTopologicallyOrientationPreserving_of_homotopic`
* `Manifold.Orientation.HomeomorphPreserves.of_homotopic`
-/

open Set Filter Module
open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Canon

open _root_.Canon

variable {n : ℕ}

/-- On a connected manifold of dimension at least two a homeomorphism preserves the orientations
or carries the one to the opposite of the other. -/
theorem isTopologicallyOrientationPreserving_homeomorph_or_neg {M N : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N] [PreconnectedSpace M]
    [Nonempty M] (hn : 2 ≤ n) (o : ManifoldOrientation (𝓡 n) M)
    (o' : ManifoldOrientation (𝓡 n) N) (h : M ≃ₜ N) :
    IsTopologicallyOrientationPreserving o o' h ∨
      IsTopologicallyOrientationPreserving o (-o') h := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  suffices key : IsTopologicallyOrientationPreservingAt o o' h x ∨
      IsTopologicallyOrientationPreservingAt o (-o') h x from
    key.imp (isTopologicallyOrientationPreserving_of_at h.continuous h.injective)
      (isTopologicallyOrientationPreserving_of_at h.continuous h.injective)
  obtain ⟨L, hL⟩ := exists_preservesOrientation (o.orient x) (o'.orient (h x))
  obtain ⟨V, hV, hVo, hFc, hFi, -⟩ := eventually_chartExpression isOpen_univ (mem_univ x)
    h.continuous.continuousOn h.injective.injOn L
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv
  have hR : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) < 0 := by
    have h1 : LinearMap.det ((ℝ ∙ v)ᗮ.reflection).toLinearEquiv.toLinearMap = -1 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simp [v]), pow_one]
    exact h1.trans_lt (by norm_num)
  have hRneg : PreservesOrientation R.symm.toLinearEquiv.toLinearMap (o.orient x)
      (-o.orient x) := by
    refine (preservesOrientation_or_neg R.symm.bijective _ _).resolve_left fun h' => ?_
    have h2 := (preservesOrientation_self_iff_det_pos _ _).1
      (h'.symm (B := R.toLinearEquiv.toLinearMap) fun z => R.symm_apply_apply z)
    exact hR.not_gt h2
  refine (LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simpa using hn) hVo hFc hFi
    (mem_of_mem_nhds hV) R hR).imp (fun hg => ⟨L, hL, ?_⟩) fun hg => ⟨R.symm.trans L,
      hRneg.comp (preservesOrientation_neg_iff.2 hL), ?_⟩
  · simpa using Bridge.otherPreservingAt_of_preservingAt hg
  · simpa [Function.comp_def] using Bridge.otherPreservingAt_of_preservingAt hg

/-- Homeomorphisms of closed connected oriented manifolds of dimension at least two that are
homotopic preserve orientation alike. -/
theorem isTopologicallyOrientationPreserving_of_homotopic {m : ℕ} (hm : 1 ≤ m)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    [IsManifold (𝓡 (m + 1)) 1 M] {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [IsManifold (𝓡 (m + 1)) 1 N]
    [CompactSpace M] [PreconnectedSpace M] {o : ManifoldOrientation (𝓡 (m + 1)) M}
    {o' : ManifoldOrientation (𝓡 (m + 1)) N} {h k : M ≃ₜ N}
    (hh : IsTopologicallyOrientationPreserving o o' h)
    (hhom : (h : C(M, N)).Homotopic (k : C(M, N))) :
    IsTopologicallyOrientationPreserving o o' k := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨k.continuous, fun x => isEmptyElim x⟩
  refine (isTopologicallyOrientationPreserving_homeomorph_or_neg
    (by omega) o o' k).resolve_right fun hk => ?_
  have : CompactSpace N := h.compactSpace
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := m) o
  obtain ⟨x₀⟩ := hM
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have h₁ := (hc.hasLocalOrientationClass (h.symm (k x₀))).pushChain_of_injective
    (f := (h : C(M, N))) h.injective hh
  rw [show (h : C(M, N)) (h.symm (k x₀)) = k x₀ from h.apply_symm_apply _] at h₁
  have h₂ : HasLocalOrientationClass o' (k x₀) (-Canon.pushChain (k : C(M, N)) (m + 1) c) := by
    simpa using ((hc.hasLocalOrientationClass x₀).pushChain_of_injective
      (f := (k : C(M, N))) k.injective hk).neg
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic hhom
    (show singularBoundary M m c = 0 from hc.isSingularCycle)
  have hw' : IsNullAway {k x₀} (Canon.pushChain (k : C(M, N)) (m + 1) c -
      Canon.pushChain (h : C(M, N)) (m + 1) c) := by
    refine ⟨-w, ?_⟩
    rw [map_neg, hw]
    convert zero_mem (chainsWithin ({k x₀} : Set N)ᶜ (m + 1)) using 1
    abel
  have h₃ := h₁.congr hw'
  have hdiff := h₃.isNullAway_sub BoundarylessManifold.isInteriorPoint h₂
  rw [sub_neg_eq_add, ← two_zsmul] at hdiff
  obtain ⟨σ, s, hσ, hnull⟩ := h₃
  have h4 := hdiff.sub (hnull.zsmul 2)
  rw [zsmul_sub, sub_sub_cancel, smul_smul] at h4
  have h0 := hσ.eq_zero_of_isNullAway_zsmul hE BoundarylessManifold.isInteriorPoint h4
  obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> simp at h0

end FurtherProofs.RationalSurgery.Canon

namespace FurtherProofs.RationalSurgery.Manifold.Orientation

open _root_.Manifold

/-- A homeomorphism of closed connected oriented manifolds of dimension at least two preserves
orientation if a homotopic one does. -/
theorem HomeomorphPreserves.of_homotopic {m : ℕ} (hm : 1 ≤ m)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    [IsManifold (𝓡 (m + 1)) 1 M] {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [IsManifold (𝓡 (m + 1)) 1 N]
    [CompactSpace M] [PreconnectedSpace M] {o : Manifold.Orientation (𝓡 (m + 1)) M}
    {o' : Manifold.Orientation (𝓡 (m + 1)) N} {h k : M ≃ₜ N}
    (hh : o.HomeomorphPreserves o' h) (hhom : (h : C(M, N)).Homotopic (k : C(M, N))) :
    o.HomeomorphPreserves o' k :=
  (o.homeomorphPreserves_toOther_iff o' k).1
      (Canon.isTopologicallyOrientationPreserving_of_homotopic
    hm ((o.homeomorphPreserves_toOther_iff o' h).2 hh) hhom)

end FurtherProofs.RationalSurgery.Manifold.Orientation

end

/-
Lengths of paths in the orbit space of a region bounded by planes.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.GeodesicBoundary.Chart
import Canon.Lemmas.Topology.Variation.LocalIsometry

/-!
# Lengths of paths in an orbit space

Let `M` be identified with the orbit space of a closed convex region `D` of hyperbolic 3-space `H³`,
bounded by totally geodesic planes, and let an atlas of `M` be given whose charts are local inverses
of the projection `D → M` up to isometries of `H³`.  The length of a path of `M`, measured by
developing it into `H³` with the charts, is its length for the metric of the orbit space, and the
distance of two points is the infimum of the lengths of the paths between them.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

variable {M : Type*} [MetricSpace M] {S : GeodesicBoundaryStructure M}
  {A : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace M}

/-- The length of a development of a path is the length of the path, if the projection preserves
the distances of the points of small balls and the inclusion of the region develops it. -/
theorem eVariationOn_development
    (hball : ∀ p : S.domain, ∃ r > 0,
      (∀ q ∈ ball p r, ∀ q' ∈ ball p r, dist (proj S q) (proj S q') = dist q q') ∧
      proj S '' ball p r = ball (proj S p) r)
    (hA : A.IsDevelopingMap (proj S) Subtype.val) {γ : unitInterval → M} (hγ : Continuous γ)
    {δ : unitInterval → UpperHalfSpace} (hδ : A.IsDevelopingMap γ δ) :
    eVariationOn δ univ = eVariationOn γ univ := by
  have key : ∀ t, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ s' ∈ U, edist (δ s) (δ s') = edist (γ s) (γ s') := by
    intro t
    obtain ⟨φ, hφ, ht⟩ := A.exists_mem_source (γ t)
    obtain ⟨p, hp⟩ := surjective_proj S (γ t)
    obtain ⟨g, hg⟩ := hδ t φ hφ ht
    obtain ⟨h, hh⟩ := hA p φ hφ (by rwa [hp])
    obtain ⟨r, hr, hdist, -⟩ := hball p
    obtain ⟨r', hr', hh'⟩ := Metric.eventually_nhds_iff_ball.1 hh
    let := S.domainAction
    have hopen : proj S '' ball p (min r r') ∈ 𝓝 (γ t) := hp ▸
      (isQuotientCoveringMap_proj S).isOpenQuotientMap.isOpenMap.image_mem_nhds
        (ball_mem_nhds p (lt_min hr hr'))
    refine ⟨_, inter_mem hg (hγ.continuousAt.preimage_mem_nhds hopen), ?_⟩
    rintro s ⟨hs, q, hq, hqs⟩ s' ⟨hs', q', hq', hqs'⟩
    have e1 : δ s = g (φ (γ s)) := hs
    have e2 : δ s' = g (φ (γ s')) := hs'
    have f1 : (q : UpperHalfSpace) = h (φ (proj S q)) :=
      hh' q (ball_subset_ball (min_le_right _ _) hq)
    have f2 : (q' : UpperHalfSpace) = h (φ (proj S q')) :=
      hh' q' (ball_subset_ball (min_le_right _ _) hq')
    rw [e1, e2, g.edist_eq, ← hqs, ← hqs', edist_dist (proj S q),
      hdist q (ball_subset_ball (min_le_left _ _) hq) q' (ball_subset_ball (min_le_left _ _) hq'),
      ← edist_dist, Subtype.edist_eq, f1, f2, h.edist_eq]
  exact le_antisymm
    (eVariationOn_univ_le_of_eventually_edist_le fun t => (key t).imp fun U h =>
      ⟨h.1, fun s hs s' hs' => (h.2 s hs s' hs').le⟩)
    (eVariationOn_univ_le_of_eventually_edist_le fun t => (key t).imp fun U h =>
      ⟨h.1, fun s hs s' hs' => (h.2 s hs s' hs').ge⟩)

/-- Where the inclusion of the region develops the projection, a path of the region develops its own
projection. -/
theorem isDevelopingMap_comp {M : Type*} [TopologicalSpace M] {S : GeodesicBoundaryStructure M}
    {A : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace M}
    (hA : A.IsDevelopingMap (proj S) Subtype.val) {T : Type*} [TopologicalSpace T]
    {c : T → S.domain} (hc : Continuous c) :
    A.IsDevelopingMap (fun t => proj S (c t)) fun t => (c t : UpperHalfSpace) := by
  intro t φ hφ ht
  obtain ⟨g, hg⟩ := hA (c t) φ hφ ht
  exact ⟨g, hc.continuousAt.eventually hg⟩

/-- **The path metric of an orbit space.**  If the inclusion of the region into hyperbolic space
develops the projection onto the manifold, the manifold carries a complete metric that gives its
topology and for which the distance of two points is the infimum of the lengths of the developments
of the paths between them. -/
theorem exists_metricSpace_iInf_eVariationOn {M : Type*} [TopologicalSpace M]
    (S : GeodesicBoundaryStructure M)
    {A : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace M}
    (hA : A.IsDevelopingMap (proj S) Subtype.val) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› ∧
      @CompleteSpace M m.toUniformSpace ∧
      (∀ p q : S.domain, @edist M m.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist
        (proj S p) (proj S q) ≤ edist p q) ∧
      (∀ x y : M, ∃ p q : S.domain, proj S p = x ∧ proj S q = y ∧
        @edist M m.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist x y = edist p q) ∧
      ∀ x y : M, @edist M m.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist x y =
        ⨅ (γ : Path x y) (δ : unitInterval → UpperHalfSpace) (_ : A.IsDevelopingMap γ δ),
          eVariationOn δ univ := by
  obtain ⟨m, htop, hproper, hle, hex, hball⟩ := exists_metricSpace S
  subst htop
  have hex' : ∀ x y : M, ∃ p q : S.domain, proj S p = x ∧ proj S q = y ∧
      edist x y = edist p q := fun x y => by
    obtain ⟨p, q, hp, hq, h⟩ := hex x y
    exact ⟨p, q, hp, hq, by rw [edist_dist, edist_dist, h]⟩
  refine ⟨m, rfl, inferInstance, fun p q => ?_, hex', fun x y => le_antisymm ?_ ?_⟩
  · rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hle p q)
  · refine le_iInf fun γ => le_iInf fun δ => le_iInf fun hδ => ?_
    rw [eVariationOn_development hball hA γ.continuous hδ]
    simpa using eVariationOn.edist_le γ (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))
  · obtain ⟨p, q, rfl, rfl, h⟩ := hex' x y
    obtain ⟨c, hc⟩ := exists_path_eVariationOn_le S p q
    let := S.domainAction
    refine iInf_le_of_le (c.map (isQuotientCoveringMap_proj S).continuous)
      (iInf_le_of_le (fun t => (c t : UpperHalfSpace))
        (iInf_le_of_le (isDevelopingMap_comp hA c.continuous) ?_))
    rw [h]
    refine le_trans (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_) hc
    exact ⟨univ, univ_mem, fun s _ s' _ => (Subtype.edist_eq (c s) (c s')).ge⟩

end ComparisonTheorems.GeodesicBoundary

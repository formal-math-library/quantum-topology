/-
Complete atlases of half-space charts come from regions bounded by planes.
-/
import Canon.Hyperbolic.GeodesicBoundary.PathMetric
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.GeodesicBoundary.CompleteAtlas
import Canon.Lemmas.GeodesicBoundary.GXStructure
import Canon.Lemmas.GeodesicBoundary.LiftLength

/-!
# Complete hyperbolic structures with totally geodesic boundary

Let `S` be a complete hyperbolic structure with totally geodesic boundary on a connected Hausdorff
space `M`, given by charts into half-spaces of hyperbolic 3-space `H³`, let `p : E → M` be its
universal covering, and `dev : E → H³` a developing map along `p`.

* `ComparisonTheorems.GeodesicBoundary.Atlas.IsComplete.pathEDist_eq`: `dev` preserves distances.
* `ComparisonTheorems.GeodesicBoundary.Atlas.IsComplete.exists_structure`: `M` is the orbit space of the
  image of `dev` by the image of the holonomy.
-/

open Set Filter Topology Hyperbolic Metric
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary

namespace Atlas

variable {M E : Type*} [TopologicalSpace M] (S : Atlas M)

/-- The charts of a hyperbolic structure with totally geodesic boundary form a half-space atlas. -/
theorem isHalfSpaceAtlas : IsHalfSpaceAtlas S.toGXStructure.atlas where
  isOpen_source := S.toGXStructure.isOpen_source
  exists_target_eq φ hφ := by
    obtain ⟨P, ⟨k, rfl⟩, U, hU, h⟩ := S.exists_halfSpace _ hφ
    exact ⟨k, U, hU, h⟩
  exists_mem_source := S.toGXStructure.exists_mem_source
  transition := S.toGXStructure.transition

variable {S} in
/-- Developments in the form used here. -/
theorem isDevelopment_iff [TopologicalSpace E] {p : C(E, M)} {dev : E → H3} :
    S.IsDevelopment p dev ↔ IsDeveloping S.toGXStructure.atlas p dev :=
  isDevelopingMap_toGXStructure.symm.trans
    ⟨fun h φ hφ e he => h e φ hφ he, fun h e φ hφ he => h φ hφ e he⟩

/-- The universal covering has a developing map. -/
theorem exists_isDevelopingMap [TopologicalSpace E] {p : C(E, M)} {e₀ : E} {x₀ : M}
    (hp : IsUniversalCovering p e₀ x₀) : ∃ dev, S.IsDevelopingMap p dev := by
  obtain ⟨hcov, _, rfl⟩ := hp
  obtain ⟨dev, hdev⟩ := exists_isDeveloping hcov.isLocalHomeomorph S.isHalfSpaceAtlas.isSideChart
    S.toGXStructure.exists_mem_source S.toGXStructure.transition
  exact ⟨dev, ⟨e₀, hcov, ‹_›, rfl⟩, isDevelopment_iff.2 hdev⟩

variable {S} in
/-- A developing map of the universal covering has exactly one holonomy. -/
theorem existsUnique_isHolonomy [TopologicalSpace E] {p : C(E, M)} {dev : E → H3}
    (h : S.IsDevelopingMap p dev) : ∃! hol, S.IsHolonomy p dev hol := by
  obtain ⟨-, hp, _, -⟩ := h.isUniversalCovering
  obtain ⟨hol, hhol, huniq⟩ := (isDevelopment_iff.1 h.isDevelopment).existsUnique_hol
    hp.isLocalHomeomorph S.isHalfSpaceAtlas.isSideChart S.toGXStructure.exists_mem_source
  exact ⟨hol, ⟨h, fun τ => funext (hhol τ)⟩,
    fun hol' h' => huniq hol' fun τ => congrFun (h'.comp_eq τ)⟩

/-- At a boundary point some chart does not map onto a neighbourhood. -/
theorem exists_target_notMem_nhds {x : M} (hx : x ∈ S.boundary) :
    ∃ φ ∈ S.toGXStructure.atlas, x ∈ φ.source ∧ φ.target ∉ 𝓝 (φ x) := by
  obtain ⟨φ, hφ, hxφ, P, -, ⟨U, -, h⟩, hfr⟩ := hx
  refine ⟨S.chart hφ, hφ, hxφ, fun hn : φ.target ∈ 𝓝 (φ x) =>
    hfr.2 (mem_interior_iff_mem_nhds.2 ?_)⟩
  rw [h] at hn
  exact mem_of_superset hn inter_subset_right

/-- The distance of the structure is the path distance of its atlas. -/
theorem isPathDistance_pathEDist : IsPathDistance S.toGXStructure.atlas (S.pathEDist (.id M)) := by
  have h : S.pathEDist (.id M) = fun x y => ⨅ (γ : Path x y) (δ : unitInterval → UpperHalfSpace)
      (_ : IsDeveloping S.toGXStructure.atlas γ δ), eVariationOn δ univ := by
    funext x y
    exact iInf_congr fun γ => iInf_congr fun δ => iInf_congr_Prop isDevelopment_iff fun _ => rfl
  rw [h]
  exact S.isHalfSpaceAtlas.isPathDistance_iInf

/-- The distance of a space over `M` is the path distance of its atlas. -/
theorem isPathDistance_liftAtlas_pathEDist [TopologicalSpace E] {p : C(E, M)}
    (hp : IsLocalHomeomorph p) :
    IsPathDistance (liftAtlas S.toGXStructure.atlas p) (S.pathEDist p) := by
  have h : S.pathEDist p = fun x y => ⨅ (γ : Path x y) (δ : unitInterval → UpperHalfSpace)
      (_ : IsDeveloping S.toGXStructure.atlas (fun t => p (γ t)) δ), eVariationOn δ univ := by
    funext x y
    exact iInf_congr fun γ => iInf_congr fun δ => iInf_congr_Prop isDevelopment_iff fun _ => rfl
  rw [h]
  exact S.isHalfSpaceAtlas.isPathDistance_liftAtlas hp

variable {S} [T2Space M] [TopologicalSpace E] {p : C(E, M)} {dev : E → H3}

namespace IsComplete

/-- The space is complete for the metric of the path distance. -/
theorem completeSpace [PreconnectedSpace M] (h : S.IsComplete) :
    letI := S.isPathDistance_pathEDist.metricSpace S.isHalfSpaceAtlas
    CompleteSpace M := by
  obtain ⟨m, hm, hc⟩ := h
  have e := S.isPathDistance_pathEDist.isPathDistance_edist S.isHalfSpaceAtlas
  set m' := S.isPathDistance_pathEDist.metricSpace S.isHalfSpaceAtlas
  have e : m.toPseudoEMetricSpace = m'.toPseudoMetricSpace.toPseudoEMetricSpace := by
    refine PseudoEMetricSpace.ext ?_
    ext x y
    exact (hm x y).trans (congrFun₂ e x y).symm
  have : m.toUniformSpace = m'.toUniformSpace := congrArg (·.toUniformSpace) e
  rwa [← this]

/-- For a complete structure, the path distances of the space and of a covering space are those of
metrics with the given topologies, and the space is complete. -/
theorem exists_metricSpace [PreconnectedSpace M] [PreconnectedSpace E] (h : S.IsComplete)
    (hp : IsCoveringMap p) : ∃ (m : MetricSpace M) (m' : MetricSpace E),
      m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› ∧
      m'.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace E› ∧
      @CompleteSpace M m.toUniformSpace ∧ (fun x y => edist x y) = S.pathEDist (.id M) ∧
      (fun x y => edist x y) = S.pathEDist p :=
  have := hp.t2Space
  have hd := S.isPathDistance_pathEDist
  have hd' := S.isPathDistance_liftAtlas_pathEDist hp.isLocalHomeomorph
  ⟨hd.metricSpace S.isHalfSpaceAtlas,
    hd'.metricSpace (S.isHalfSpaceAtlas.liftAtlas hp.isLocalHomeomorph), rfl, rfl,
    h.completeSpace, hd.isPathDistance_edist _, hd'.isPathDistance_edist _⟩

/-- **The developing map of a complete structure preserves distances.** -/
theorem pathEDist_eq [PreconnectedSpace M] (h : S.IsComplete) (hdev : S.IsDevelopingMap p dev)
    (x y : E) : S.pathEDist p x y = edist (dev x) (dev y) := by
  obtain ⟨-, hp, _, -⟩ := hdev.isUniversalCovering
  have hd := S.isPathDistance_pathEDist
  have hd' := S.isPathDistance_liftAtlas_pathEDist hp.isLocalHomeomorph
  obtain ⟨m, m', rfl, rfl, hc, e, e'⟩ := h.exists_metricSpace hp
  rw [← e] at hd
  rw [← e'] at hd' ⊢
  have h := (isDevelopment_iff.1 hdev.isDevelopment).isometry S.isHalfSpaceAtlas hp hd hd'
  exact (h.edist_eq x y).symm

/-- **A complete structure with boundary is an orbit space.** The developing map of the universal
covering identifies the space with the orbit space of its image by the image of the holonomy. -/
theorem exists_structure [ConnectedSpace M] (h : S.IsComplete) (hbd : S.boundary.Nonempty)
    {hol : deckTransformations p →* (H3 ≃ᵢ H3)} (hhol : S.IsHolonomy p dev hol) :
    IsEmbedding dev ∧ ∃ T : GeodesicBoundaryStructure M, region T = range dev ∧
      hol.range = T.Γ ∧ ∀ x, ∃ hx, regionProj T ⟨dev x, hx⟩ = p x := by
  obtain ⟨-, hp, _, -⟩ := hhol.isDevelopingMap.isUniversalCovering
  have hA := S.isHalfSpaceAtlas
  have hd := S.isPathDistance_pathEDist
  have hd' := S.isPathDistance_liftAtlas_pathEDist hp.isLocalHomeomorph
  obtain ⟨m, m', rfl, rfl, hc, e, e'⟩ := h.exists_metricSpace hp
  rw [← e] at hd
  rw [← e'] at hd'
  have hD := isDevelopment_iff.1 hhol.isDevelopingMap.isDevelopment
  obtain ⟨x, hx⟩ := hbd
  obtain ⟨φ, hφ, hxφ, hn⟩ := S.exists_target_notMem_nhds hx
  obtain ⟨T, hT, hΓ, hproj⟩ := hD.exists_structure hA hp hd hd'
    (fun τ => congrFun (hhol.comp_eq τ)) ⟨φ, hφ, x, hxφ, hn⟩
  exact ⟨(hD.isometry hA hp hd hd').isEmbedding, T, hT, hΓ.symm, fun x =>
    ⟨hT.superset (mem_range_self x), T.homeomorph.symm_apply_eq.2 (hproj x _).symm⟩⟩

end IsComplete

end Atlas

end ComparisonTheorems.GeodesicBoundary

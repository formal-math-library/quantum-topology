/-
Compact manifolds with half-space charts are orbit spaces of regions bounded by planes.
-/
import Canon.Lemmas.GeodesicBoundary.CompleteAtlas
import Canon.Lemmas.GeodesicBoundary.Orbit

/-!
# Compact manifolds with half-space charts

The path distance of an atlas of half-space charts on a compact connected Hausdorff space is
complete.  So the developing map of the universal covering presents the space as the orbit space of
a region of hyperbolic 3-space that is bounded by planes.

* `ComparisonTheorems.GeodesicBoundary.exists_structure_of_compactSpace`.
-/

open Set Filter Topology Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

/-- **A compact space with half-space charts is an orbit space.** Let some point of a compact
connected Hausdorff space lie over the boundary of the image of a half-space chart.  Then the space
is the orbit space of a region bounded by planes, and near each point of the region the projection
is an isometry in the charts. -/
theorem exists_structure_of_compactSpace {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {A : Set (PartialHomeomorph M UpperHalfSpace)}
    (hA : IsHalfSpaceAtlas A) (hbd : ∃ φ ∈ A, ∃ x ∈ φ.source, φ.target ∉ 𝓝 (φ x)) :
    ∃ Q : GeodesicBoundaryStructure M, ∀ (x : Q.domain), ∀ φ ∈ A, proj Q x ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ᶠ y : Q.domain in 𝓝 x, (y : UpperHalfSpace) = g (φ (proj Q y)) := by
  obtain ⟨d, hd⟩ := hA.exists_isPathDistance
  let := hd.metricSpace hA
  rw [← hd.isPathDistance_edist hA] at hd
  obtain ⟨E, _, p, hp, hsurj, hsc⟩ := exists_universalCovering hA.isSideChart hA.exists_mem_source
  have hloc := hp.isLocalHomeomorph
  have hA' := hA.liftAtlas hloc
  have : T2Space E := ⟨fun x y hxy => by
    by_cases h : p x = p y
    · exact hp.isSeparatedMap x y h hxy
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation h
      exact ⟨_, _, hU.preimage hp.continuous, hV.preimage hp.continuous, hx, hy,
        hUV.preimage p⟩⟩
  obtain ⟨d', hd'⟩ := hA'.exists_isPathDistance
  let := hd'.metricSpace hA'
  rw [← hd'.isPathDistance_edist hA'] at hd'
  obtain ⟨dev, hdev⟩ := exists_isDeveloping hloc hA.isSideChart hA.exists_mem_source hA.transition
  obtain ⟨hol, hhol, -⟩ := hdev.existsUnique_hol hloc hA.isSideChart hA.exists_mem_source
  obtain ⟨Q, hQ, -, hQp⟩ := hdev.exists_structure hA hp hd hd' hhol hbd
  have hmem : ∀ e, dev e ∈ Q.domain := fun e => hQ ▸ mem_range_self e
  have hproj : ∀ e, proj Q ⟨dev e, hmem e⟩ = p e := fun e => by
    rw [proj, ← hQp e, Q.homeomorph.symm_apply_apply]
  refine ⟨Q, fun x φ hφ hx => ?_⟩
  obtain ⟨e, he⟩ : (x : UpperHalfSpace) ∈ range dev := hQ ▸ x.2
  obtain rfl : ⟨dev e, hmem e⟩ = x := Subtype.ext he
  rw [hproj] at hx
  obtain ⟨g, hg⟩ := hdev φ hφ e hx
  -- the developing map is a homeomorphism onto the region
  have hD : IsEmbedding fun q => (⟨dev q, hmem q⟩ : Q.domain) :=
    (hdev.isometry hA hp hd hd').isEmbedding.codRestrict _ hmem
  have hrange : range (fun q => (⟨dev q, hmem q⟩ : Q.domain)) = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨q, hq⟩ : (y : UpperHalfSpace) ∈ range dev := hQ ▸ y.2
      exact ⟨q, Subtype.ext hq⟩
  refine ⟨g, ?_⟩
  rw [← nhdsWithin_univ, ← hrange, ← hD.map_nhds_eq e, eventually_map]
  exact hg.mono fun q hq => by rw [hproj]; exact hq

end ComparisonTheorems.GeodesicBoundary

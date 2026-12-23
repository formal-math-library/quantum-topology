/-
The spheres of two manifolds in their union.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Wall
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Capping

/-!
# Spheres in a union

If two manifolds bounded by a surface are cut along disjoint spheres and capped, then their union is
cut along all these spheres, and capped it is the union of the cappings.

## Main results

* `UniversalPairing.IsCapping.exists_sphereFamily_union`.
-/

open Set Metric Filter Function Topology BordismB KneserMilnor TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {S : ClosedOrientedManifold 2} {A B A' B' : SigmaManifold S}

/-- A collar of a sphere does not meet the boundary. -/
theorem notMem_range_boundaryMap {c : S2 × ℝ → A.carrier} (hc : IsOpenEmbedding c) (q : S2 × ℝ) :
    c q ∉ range A.boundaryMap := fun h => by
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial
    (EuclideanSpace ℝ (Fin 3))
  have hb : c q ∈ boundary 3 A.carrier := by
    rw [boundary_eq_modelBoundary]
    exact A.isBoundary_boundaryMap.2.2.1 ▸ h
  rw [mem_boundary_iff_of_isOpenEmbedding hc, ← mem_boundary_iff_of_isOpenEmbedding hr,
    boundary_euclideanSpace] at hb
  exact hb

/-- Such a collar stays a collar in a closed manifold that contains the piece. -/
theorem isOpenEmbedding_comp_collar {X : ClosedOrientedManifold 3}
    {o : Manifold.Orientation (𝓡 3) X.carrier} {i : A.carrier → X.carrier}
    (hi : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ i) (ho : A.orientation.Preserves o i) (hii : Injective i)
    {c : S2 × ℝ → A.carrier} (hc : IsOpenEmbedding c) : IsOpenEmbedding (i ∘ c) := by
  refine .of_continuous_injective_isOpenMap (hi.continuous.comp hc.continuous)
    (hii.comp hc.injective) (isOpenMap_iff_nhds_le.2 fun q => ?_)
  rw [← map_map, hc.map_nhds_eq,
    (isLocalDiffeomorphAt_of_notMem_range hi ho (notMem_range_boundaryMap hc q)).map_nhds_eq']
  rfl

variable {F : Set (Set A.carrier)} {G : Set (Set B.carrier)} {f : A.carrier → A'.carrier}
  {g : B.carrier → B'.carrier}

/-- **The spheres of two manifolds in their union**: the union is cut along all of them, and capped
it is the union of the cappings. -/
theorem IsCapping.exists_sphereFamily_union (hF : IsSphereFamily F) (hG : IsSphereFamily G)
    (hf : IsCapping ∅ id (⋃₀ F) f) (hg : IsCapping ∅ id (⋃₀ G) g) {X X' : ClosedOrientedManifold 3}
    (hX : A.IsUnion B X) (hX' : A'.IsUnion B' X') :
    ∃ (Fs : Set (Set X.carrier)) (q : X.carrier → X'.carrier), IsSphereFamily Fs ∧
      Fs.ncard = F.ncard + G.ncard ∧ IsPuncturing (cut Fs) q ∧
      cut Fs ⊆ closure {z | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q z ∧
        X.orientation.PreservesAt X'.orientation q z} := by
  obtain ⟨a, b, i, j, h⟩ := hX
  obtain ⟨a', b', i', j', h'⟩ := hX'
  obtain ⟨q, -, hq, -, -, hqd⟩ := hf.exists_union hg h h'
  obtain ⟨ha, -, hi, hj, hii, hji, -, heq, hio, hjo, -⟩ := h
  have hoff : ∀ T ∈ F, ∀ x ∈ T, ∀ y, i x ≠ j y := fun T hT x hx y hxy => by
    obtain ⟨c, hc, rfl⟩ := hF.isBicollared T hT
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨p, hp, -⟩ := (heq _ _).1 hxy
    exact notMem_range_boundaryMap hc (u, 0) ⟨p, hp.symm⟩
  have hsU : ⋃₀ ((i '' ·) '' F ∪ (j '' ·) '' G) = i '' ⋃₀ F ∪ j '' ⋃₀ G := by
    rw [sUnion_union, image_sUnion, image_sUnion]
  have hcut : cut ((i '' ·) '' F ∪ (j '' ·) '' G) = (i '' ⋃₀ F ∪ j '' ⋃₀ G)ᶜ := congrArg _ hsU
  have hFs : IsSphereFamily ((i '' ·) '' F ∪ (j '' ·) '' G) := by
    refine ⟨(hF.finite.image _).union (hG.finite.image _), ?_, ?_⟩
    · rintro _ (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩) _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) hne
      · exact disjoint_image_of_injective hii (hF.pairwiseDisjoint hT hU fun e => hne (e ▸ rfl))
      · refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
        exact hoff T hT x hx y hxy.symm
      · refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
        exact hoff U hU y hy x hxy
      · exact disjoint_image_of_injective hji (hG.pairwiseDisjoint hT hU fun e => hne (e ▸ rfl))
    · rintro _ (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
      · obtain ⟨c, hc, rfl⟩ := hF.isBicollared T hT
        exact ⟨i ∘ c, isOpenEmbedding_comp_collar hi hio hii hc, range_comp i _⟩
      · obtain ⟨c, hc, rfl⟩ := hG.isBicollared T hT
        exact ⟨j ∘ c, isOpenEmbedding_comp_collar hj hjo hji hc, range_comp j _⟩
  refine ⟨_, q, hFs, ?_, hcut ▸ hq, fun z hz => ?_⟩
  · rw [ncard_union_eq ?_ (hF.finite.image _) (hG.finite.image _),
      ncard_image_of_injective _ hii.image_injective,
      ncard_image_of_injective _ hji.image_injective]
    refine disjoint_left.2 ?_
    rintro _ ⟨T, hT, rfl⟩ ⟨U, hU, hUT⟩
    obtain ⟨x, hx⟩ := (hF.isBicollared T hT).isConnected.nonempty
    obtain ⟨y, hy, hxy⟩ := hUT.superset (mem_image_of_mem i hx)
    exact hoff T hT x hx y hxy.symm
  · by_cases hzb : z ∈ range (i ∘ A.boundaryMap)
    · obtain ⟨p, rfl⟩ := hzb
      have hc : Continuous fun t : ℝ => i (a (Manifold.halfLineMk t, p)) :=
        hi.continuous.comp (ha.1.contMDiff.continuous.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const))
      have hlim : Tendsto (fun t : ℝ => i (a (Manifold.halfLineMk t, p))) (𝓝[>] 0)
          (𝓝 ((i ∘ A.boundaryMap) p)) := by
        rw [comp_apply, ← ha.2.2 p]
        exact hc.continuousWithinAt
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [hlim.eventually (hFs.isOpen_cut.mem_nhds hz), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      refine hqd _ (hcut.subset ht) ?_
      rintro ⟨p', hp'⟩
      have h1 := congrArg (fun r => Manifold.halfLineCoord r.1)
        (ha.2.1 ((ha.2.2 p').trans (hii hp')))
      simp only [Manifold.halfLineCoord_mk, max_self] at h1
      rw [max_eq_left ht0.le] at h1
      exact ht0.ne h1
    · exact subset_closure (hqd z (hcut.subset hz) hzb)

end UniversalPairing

/-
The relative homology class of a lasagna filling: existence, uniqueness and the empty link.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.FurtherTheory.Lasagna.RelativeEmpty
import Canon.Lemmas.FurtherTheory.Lasagna.SurfaceReparametrisation
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.SingularHomology.TorusDegree

/-!
# The class of a filling relative to its boundary link

Every filling of a manifold with a boundary link represents exactly one class of the second
homology relative to the link.  For the empty link this is the class in the second homology.

## Main results

* `Lasagna.Filling.exists_hasRelativeClass`, `Lasagna.Filling.HasRelativeClass.unique`.
* `Lasagna.Filling.hasClass_iff_hasRelativeClass`: the empty link.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function Metric Set

noncomputable section

namespace Lasagna

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι : Type} [Finite ι] {L : ι → SphereLink} {bd : OrientedFramedLink I W}

omit [FiniteDimensional ℝ E] in
/-- The points of the boundary link of a filling form a closed set. -/
theorem Filling.isClosed_carrier_boundary (F : Filling o bd L) : IsClosed bd.carrier := by
  obtain ⟨S, _, _, _, _, _, -, i, -, hi, -, -, -, -, -, hcar, -⟩ :=
    F.surface.exists_parametrization'
  rw [← F.inter_boundary', hcar]
  exact (isCompact_range hi.continuous).isClosed.inter (I.isClosed_boundary (n := ∞) (by simp))

omit [FiniteDimensional ℝ E] in
/-- The balls of a filling miss the boundary link. -/
theorem Filling.disjoint_carrier_boundary (F : Filling o bd L) :
    Disjoint bd.carrier (⋃ i, (F.ball i).image) := by
  refine disjoint_left.2 fun x hx hb => ?_
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hb
  obtain ⟨U, -, hU, -, -, -, hint⟩ := (F.ball i).exists_open'
  rw [← F.inter_boundary'] at hx
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint p (hU hp)) hx.2

omit [FiniteDimensional ℝ E] in
/-- The boundary of the surface of a filling lies on the link and in the balls. -/
theorem Filling.boundary_subset (F : Filling o bd L) :
    F.surface.boundary ⊆ bd.carrier ∪ ⋃ i, (F.ball i).image := by
  rw [F.boundary_eq']
  refine union_subset_union_right _ (iUnion_mono fun i => ?_)
  rintro _ ⟨p, -, rfl⟩
  exact ⟨p, sphere_subset_closedBall p.2, rfl⟩

/-- The class of a chain relative to a subset is the one of its image among the relative chains. -/
theorem relativeClass_eq {W : Type} [TopologicalSpace W] (B : Set W) (z : singularChain W 2) :
    relativeClass B z = relChainClass B 2 z := by
  rw [relativeClass, complexChain_eq]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Existence.**  Every filling represents a class relative to its boundary link. -/
theorem Filling.exists_hasRelativeClass (F : Filling o bd L) : ∃ x, F.HasRelativeClass x := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, hi₀, hinj₀, hd₀, -, -, -, hcar, hbdy, hframes, -⟩ :=
    F.surface.exists_parametrization'
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface o₀
  let j : C(S₀, W) := ⟨i₀, hi₀.continuous⟩
  have hmem : singularChainBoundary W 2 (singularChainPush 2 j z) ∈
      singularChainsIn W (bd.carrier ∪ ⋃ i, (F.ball i).image) 1 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ j
      (fun s hs => F.boundary_subset (hbdy.symm.subset ⟨s, hs, rfl⟩)) hz.2.1
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed
    F.isClosed_carrier_boundary
    (isClosed_iUnion_of_finite fun i => (F.ball i).isCompact_image.isClosed)
    F.disjoint_carrier_boundary hmem
  have h0 : singularChainBoundary W 1 a + singularChainBoundary W 1 b = 0 := by
    rw [← map_add, ← hab]
    exact singularChainBoundary_singularChainBoundary 0 _
  have hb0 : singularChainBoundary W 1 b = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint F.disjoint_carrier_boundary ?_
      (singularChainBoundary_mem_singularChainsIn (n := 1) hb)
    rw [eq_neg_of_add_eq_zero_right h0]
    exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn (n := 1) ha)
  obtain ⟨c, hc, hc'⟩ := exists_boundary_eq_of_mem_iUnion (k := 0) F.disjoint'
    (Or.inr fun i => (F.ball i).isCompact_image.isClosed)
    (fun i => (F.ball i).contractibleSpace_image) hb hb0
  refine ⟨_, S₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o₀, j,
    z, -c, hi₀, hinj₀, hcar.symm, fun s b hb => ?_, hz, Submodule.neg_mem _ hc, ?_, rfl⟩
  · rw [hframes]
    exact ⟨s, b, hb, rfl⟩
  · change singularChainBoundary W 2 (singularChainPush 2 j z + -c) ∈ _
    rwa [map_add, map_neg, hc', hab, add_neg_cancel_right]

/-- **Uniqueness.**  A filling represents one class only. -/
theorem Filling.HasRelativeClass.unique {F : Filling o bd L}
    {x x' : relativeHomology ℤ (univ : Set W) bd.carrier (subset_univ _) 2}
    (hx : F.HasRelativeClass x) (hx' : F.HasRelativeClass x') : x = x' := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  obtain ⟨S', _, _, _, _, _, oS', j', z', c', hj', hinj', hr', hfr', hz', hc', hcyc', rfl⟩ := hx'
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) ∈ _ at hcyc
  change singularChainBoundary W 2 (singularChainPush 2 j' z' + c') ∈ _ at hcyc'
  obtain ⟨w, u, hu, hw⟩ := F.surface.homologousRel_boundary_of_frames hz hz' hj hj' hinj hinj' hr
    hr' hfr hfr'
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed
    F.isClosed_carrier_boundary
    (isClosed_iUnion_of_finite fun i => (F.ball i).isCompact_image.isClosed)
    F.disjoint_carrier_boundary (singularChainsIn_mono F.boundary_subset _ hu)
  have hmem : b + c' - c ∈ singularChainsIn W (⋃ i, (F.ball i).image) 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ hb hc') hc
  have heq : b + c' - c = (singularChainPush 2 j' z' + c') - (singularChainPush 2 j z + c) -
      singularChainBoundary W 3 w - a := by
    rw [hw]
    abel
  have h0 : singularChainBoundary W 2 (b + c' - c) = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint F.disjoint_carrier_boundary ?_
      (singularChainBoundary_mem_singularChainsIn (n := 2) hmem)
    rw [heq, map_sub, map_sub, map_sub,
      show singularChainBoundary W 2 (singularChainBoundary W 3 w) = 0 from
        singularChainBoundary_singularChainBoundary 1 w, sub_zero]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hcyc' hcyc)
      (singularChainBoundary_mem_singularChainsIn (n := 2) ha)
  obtain ⟨e, -, he⟩ := exists_boundary_eq_of_mem_iUnion F.disjoint'
    (Or.inr fun i => (F.ball i).isCompact_image.isClosed)
    (fun i => (F.ball i).contractibleSpace_image) hmem h0
  rw [relativeClass_eq, relativeClass_eq]
  refine relChainClass_eq_of_homologousRel hcyc ⟨w + e, a, ha, ?_⟩
  rw [map_add, show singularChainBoundary W (2 + 1) e = _ from he, hw]
  change _ = singularChainPush 2 j' z' + c' - (singularChainPush 2 j z + c) - a
  abel

/-- **The empty link.**  A filling with empty boundary link represents a class exactly if it
represents its image relative to the link. -/
theorem Filling.hasClass_iff_hasRelativeClass (F : Filling o (OrientedFramedLink.empty I W) L)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) :
    F.HasClass x ↔ F.HasRelativeClass
      ((ZeroSetChart.toRelative ℤ (OrientedFramedLink.empty I W).carrier 2).hom x) := by
  have he : (OrientedFramedLink.empty I W).carrier = ∅ := by
    simp [OrientedFramedLink.carrier, OrientedFramedLink.empty]
  have : IsEmpty (OrientedFramedLink.empty I W).carrier := isEmpty_coe_sort.2 he
  have key : ∀ y, F.HasClass y → F.HasRelativeClass
      ((ZeroSetChart.toRelative ℤ (OrientedFramedLink.empty I W).carrier 2).hom y) := by
    rintro _ ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    refine ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · rw [h7]
      exact zero_mem _
    · rw [complexChain_eq, relativeClass_eq]
      exact ZeroSetChart.toRelative_cycleClass _ 1 _ h7
  refine ⟨key x, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := F.exists_hasClass
  exact ZeroSetChart.injective_toRelative 2 ((key y hy).unique hx) ▸ hy

end Lasagna

end

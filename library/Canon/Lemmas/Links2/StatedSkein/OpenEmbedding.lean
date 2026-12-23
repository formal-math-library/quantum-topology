/-
Injective maps between manifolds with boundary of one dimension are open embeddings.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# Injective maps that respect the boundary

A continuous injective map between manifolds with boundary, or with corners, of one finite
dimension is an open embedding if it sends boundary points to boundary points.  In the interior
this is invariance of domain; near a boundary point the image of the interior is open and closed in
the interior of a small part of the target.

## Main statements

* `Brouwer.isOpenMap_of_injective_of_boundary`,
  `Brouwer.isOpenEmbedding_of_injective_of_boundary`.
-/

open Set Metric Filter Topology Module
open scoped Manifold

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A continuous injective map between manifolds with boundary of one dimension which sends
boundary points to boundary points is open. -/
theorem isOpenMap_of_injective_of_boundary (hdim : finrank ℝ E = finrank ℝ E') {j : M → M'}
    (hj : Continuous j) (hinj : Function.Injective j)
    (hb : ∀ x ∈ I.boundary M, j x ∈ I'.boundary M') : IsOpenMap j := by
  refine isOpenMap_iff_nhds_le.2 fun x N hN => ?_
  set φ := extChartAt I x with hφ
  set φ' := extChartAt I' (j x) with hφ'
  have hN' : j ⁻¹' N ∩ j ⁻¹' φ'.source ∈ 𝓝 x :=
    inter_mem hN (hj.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (j x)))
  have hA : φ.target ∩ φ.symm ⁻¹' (j ⁻¹' N ∩ j ⁻¹' φ'.source) ∈ 𝓝[range I] φ x := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    have h := extChartAt_preimage_mem_nhdsWithin (I := I) (s := univ)
      (mem_nhdsWithin_of_mem_nhds hN')
    rwa [preimage_univ, univ_inter] at h
  obtain ⟨R', hR', hRA'⟩ := Metric.mem_nhdsWithin_iff.1 hA
  obtain ⟨R, hR, hRR⟩ : ∃ R, 0 < R ∧ R < R' := exists_between hR'
  set K : Set E := closedBall (φ x) R ∩ range I with hK
  have hKA : ∀ k ∈ K, k ∈ φ.target ∧ j (φ.symm k) ∈ N ∧ j (φ.symm k) ∈ φ'.source := fun k hk =>
    hRA' ⟨closedBall_subset_ball hRR hk.1, hk.2⟩
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right I.isClosed_range
  set f : E → E' := fun k => φ' (j (φ.symm k)) with hf
  have hfc : ContinuousOn f K := (continuousOn_extChartAt (j x)).comp
    (hj.comp_continuousOn ((continuousOn_extChartAt_symm x).mono fun k hk => (hKA k hk).1))
    fun k hk => (hKA k hk).2.2
  have hfi : InjOn f K := fun k hk l hl h => φ.symm.injOn (hKA k hk).1 (hKA l hl).1
    (hinj (φ'.injOn (hKA k hk).2.2 (hKA l hl).2.2 h))
  have hpK : φ x ∈ K := ⟨mem_closedBall_self hR.le, mem_range_self _⟩
  have hfp : f (φ x) = φ' (j x) := by
    rw [hf]
    simp only [hφ, extChartAt_to_inv]
  have hfr : ∀ k ∈ K, k ∈ frontier (range I) → f k ∈ frontier (range I') := fun k hk hkf => by
    have h1 : φ.symm k ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact φ.map_target (hKA k hk).1
    have h2 : I (chartAt H x (φ.symm k)) = k := φ.right_inv (hKA k hk).1
    have h3 : j (φ.symm k) ∈ (chartAt H' (j x)).source := by
      rw [← extChartAt_source I']
      exact (hKA k hk).2.2
    exact (isBoundaryPoint_iff_of_mem_source I' _ h3).1
      (hb _ ((isBoundaryPoint_iff_of_mem_source I _ h1).2 (h2.symm ▸ hkf)))
  have hfr' : ∀ k, f k ∈ range I' := fun k => mem_range_self _
  -- the image of the interior
  set U : Set E := ball (φ x) R ∩ interior (range I) with hU
  have hUK : U ⊆ K := inter_subset_inter ball_subset_closedBall interior_subset
  have hVo : IsOpen (f '' U) := isOpen_image_of_injOn_of_finrank_eq hdim
    (isOpen_ball.inter isOpen_interior) (hfc.mono hUK) (hfi.mono hUK)
  -- the sphere does not come near the image of the centre
  have hS : IsClosed (f '' (K ∩ sphere (φ x) R)) :=
    ((hKc.inter_right isClosed_sphere).image_of_continuousOn (hfc.mono inter_subset_left)).isClosed
  have hpS : f (φ x) ∉ f '' (K ∩ sphere (φ x) R) := by
    rintro ⟨k, ⟨hk, hks⟩, h⟩
    rw [hfi hk hpK h, mem_sphere, dist_self] at hks
    exact hR.ne hks
  obtain ⟨s, hs, hsS⟩ := Metric.mem_nhds_iff.1 (hS.isOpen_compl.mem_nhds hpS)
  set W : Set E' := ball (f (φ x)) s ∩ interior (range I') with hW
  have hWV : W ⊆ f '' U := by
    refine ((convex_ball _ _).inter
      I'.convex_range.interior).isPreconnected.subset_of_closure_inter_subset hVo ?_ ?_
    · have h1 : φ x ∈ closure U :=
        isOpen_ball.inter_closure ⟨mem_ball_self hR, I.range_subset_closure_interior hpK.2⟩
      have h2 : f ⁻¹' ball (f (φ x)) s ∈ 𝓝[U] φ x :=
        ((hfc _ hpK).mono hUK).preimage_mem_nhdsWithin (ball_mem_nhds _ hs)
      have : (𝓝[U] φ x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
      obtain ⟨k, hk, hkU⟩ := Filter.nonempty_of_mem (inter_mem h2 self_mem_nhdsWithin)
      exact ⟨f k, ⟨hk, interior_maximal (forall_mem_image.2 fun k _ => hfr' k) hVo
        (mem_image_of_mem f hkU)⟩, mem_image_of_mem f hkU⟩
    · rintro w ⟨hw, hwW⟩
      obtain ⟨k, hk, rfl⟩ := closure_minimal (image_mono hUK)
        (hKc.image_of_continuousOn hfc).isClosed hw
      refine mem_image_of_mem f ⟨lt_of_le_of_ne hk.1 fun h => hsS hwW.1 ⟨k, ⟨hk, h⟩, rfl⟩, ?_⟩
      by_contra hki
      have h1 : k ∈ frontier (range I) := by
        rw [I.isClosed_range.frontier_eq]
        exact ⟨hk.2, hki⟩
      exact (hfr k hk h1).2 hwW.2
  -- the image of the compact part is a neighbourhood
  have hclos : ball (f (φ x)) s ∩ range I' ⊆ f '' K := fun w hw =>
    closure_minimal (hWV.trans (image_mono hUK)) (hKc.image_of_continuousOn hfc).isClosed
      (isOpen_ball.inter_closure ⟨hw.1, I'.range_subset_closure_interior hw.2⟩)
  have hball : φ' ⁻¹' ball (f (φ x)) s ∈ 𝓝 (j x) :=
    (continuousAt_extChartAt (j x)).preimage_mem_nhds (hfp ▸ ball_mem_nhds _ hs)
  filter_upwards [hball, extChartAt_source_mem_nhds (I := I') (j x)] with y hy hys
  obtain ⟨k, hk, h⟩ := hclos ⟨hy, mem_range_self _⟩
  exact φ'.injOn (hKA k hk).2.2 hys h ▸ (hKA k hk).2.1

/-- A continuous injective map between manifolds with boundary of one dimension which sends
boundary points to boundary points is an open embedding. -/
theorem isOpenEmbedding_of_injective_of_boundary (hdim : finrank ℝ E = finrank ℝ E') {j : M → M'}
    (hj : Continuous j) (hinj : Function.Injective j)
    (hb : ∀ x ∈ I.boundary M, j x ∈ I'.boundary M') : IsOpenEmbedding j :=
  .of_continuous_injective_isOpenMap hj hinj (isOpenMap_of_injective_of_boundary hdim hj hinj hb)

end Brouwer

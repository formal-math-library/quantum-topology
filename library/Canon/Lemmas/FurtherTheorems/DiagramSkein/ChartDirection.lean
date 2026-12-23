/-
Half-plane charts of an oriented surface with the same direction along the boundary.
-/
import Canon.Lemmas.MixedLemmas.Skein.EndChartsExist

/-!
# The direction of half-plane charts along the boundary

The half-plane charts of an oriented surface which reverse the orientation run along the boundary in
the same direction.  Conversely, a half-plane chart with a connected domain which runs in this
direction reverses the orientation.

## Main results

* `MixedLemmas.Skein.lt_of_preservesAt_neg`, `MixedLemmas.Skein.preservesAt_neg_of_lt`: the two
  directions.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}
  {χ κ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- Half-plane charts which reverse the orientation run along the boundary in the same direction. -/
theorem lt_of_preservesAt_neg (hχ : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) χ)
    (hκ : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) κ)
    (hχo : ∀ x ∈ χ.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) χ x)
    (hκo : ∀ x ∈ κ.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) κ x) {u v : ℝ}
    (huv : u < v)
    (hm : ∀ w ∈ Icc u v, halfPoint 0 w ∈ χ.target ∧ χ.symm (halfPoint 0 w) ∈ κ.source) :
    (κ (χ.symm (halfPoint 0 u))).1 1 < (κ (χ.symm (halfPoint 0 v))).1 1 := by
  set e := κ.symm.trans χ
  have hes : ∀ z, z ∈ e.source ↔ z ∈ κ.target ∧ κ.symm z ∈ χ.source := fun z => Iff.rfl
  have hd : ∀ {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)},
      SurfaceDiagram.IsSmoothChart (𝓡∂ 2) χ → ∀ w ∈ χ.source,
        MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) χ w := fun h w hw =>
    (h.1.contMDiffAt (OpenPartialHomeomorph.open_source _ |>.mem_nhds hw)).mdifferentiableAt
      (by simp)
  have ho : ∀ x ∈ e.source, SurfaceDiagram.halfPlaneOrientation.PreservesAt
      SurfaceDiagram.halfPlaneOrientation e x := fun x hx => by
    obtain ⟨hx1, hx2⟩ := hx
    have hw : κ.symm x ∈ κ.source := κ.map_target hx1
    have hxw : κ (κ.symm x) = x := κ.right_inv hx1
    have hed : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x :=
      (hd hχ _ hx2).comp x ((hκ.2.contMDiffAt (κ.open_target.mem_nhds hx1)).mdifferentiableAt
        (by simp))
    have h1 : o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (e ∘ κ) (κ.symm x) := by
      refine (hχo _ hx2).congr_of_eventuallyEq ?_
      filter_upwards [κ.open_source.mem_nhds hw] with y hy
      show χ y = χ (κ.symm (κ y))
      rw [κ.left_inv hy]
    have h2 := (hκo _ hw).of_comp_right h1 (by rwa [hxw]) (hd hκ _ hw)
    rw [hxw] at h2
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h2
  have hp : ∀ w ∈ Icc u v, κ (χ.symm (halfPoint 0 w)) ∈ e.source ∧
      e (κ (χ.symm (halfPoint 0 w))) = halfPoint 0 w := fun w hw => by
    obtain ⟨h1, h2⟩ := hm w hw
    refine ⟨⟨κ.map_source h2, ?_⟩, ?_⟩
    · show κ.symm (κ _) ∈ χ.source
      rw [κ.left_inv h2]
      exact χ.map_target h1
    · show χ (κ.symm (κ _)) = _
      rw [κ.left_inv h2, χ.right_inv h1]
  obtain ⟨hp1, hp2⟩ := hp v ⟨huv.le, le_rfl⟩
  obtain ⟨hq1, hq2⟩ := hp u ⟨le_rfl, huv.le⟩
  refine SurfaceDiagram.lt_of_preservesAt_chart e ho hp1 hq1 ?_ ?_ ?_ fun z hz h1 h2 => ?_
  · rw [hp2]
    exact max_self 0
  · rw [hq2]
    exact max_self 0
  · rw [hp2, hq2]
    exact huv
  · rw [hq2] at h1
    rw [hp2] at h2
    obtain ⟨h3, h4⟩ := hm (z.1 1) ⟨h1, h2⟩
    have h5 := halfPoint_eta z
    rw [hz] at h5
    rw [h5] at h3 h4
    exact ⟨h3, h4⟩

/-- A half-plane chart which runs along the boundary in the direction of a chart that reverses the
orientation reverses the orientation. -/
theorem preservesAt_neg_of_lt (hχ : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) χ)
    (hχs : IsPreconnected χ.source) (hκ : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) κ)
    (hκo : ∀ x ∈ κ.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) κ x) {u v : ℝ}
    (huv : u < v)
    (hm : ∀ w ∈ Icc u v, halfPoint 0 w ∈ χ.target ∧ χ.symm (halfPoint 0 w) ∈ κ.source)
    (hlt : (κ (χ.symm (halfPoint 0 u))).1 1 < (κ (χ.symm (halfPoint 0 v))).1 1) :
    ∀ x ∈ χ.source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) χ x := by
  refine (o.forall_preservesAt_or_forall_neg HalfPlaneBand.halfPlaneOrientation (n := ∞) (by simp)
    hχs fun x hx => hχ.isLocalDiffeomorphAt hx).resolve_left fun h => ?_
  have hs : ∀ w, (χ.trans SurfaceDiagram.flipChart).symm (halfPoint 0 w) =
      χ.symm (halfPoint 0 (-w)) := fun w =>
    congrArg χ.symm (SurfaceDiagram.flipChart_symm_pt (max 0 0) w (le_max_right _ _))
  have h1 := lt_of_preservesAt_neg (o := o) (χ := χ.trans SurfaceDiagram.flipChart)
    (hχ.trans SurfaceDiagram.isSmoothChart_flipChart.1 SurfaceDiagram.isSmoothChart_flipChart.2)
    hκ (fun x hx => ?_) hκo (neg_lt_neg huv) fun w hw => ?_
  · rw [hs, hs, neg_neg, neg_neg] at h1
    exact h1.not_gt hlt
  · have h2 : o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation)
        (SurfaceDiagram.flipChart ∘ χ) x :=
      Manifold.Orientation.PreservesAt.comp (preservesAt_neg_flipChart _) (h x hx.1)
        ((SurfaceDiagram.isSmoothChart_flipChart.1.contMDiffAt
          (Filter.univ_mem)).mdifferentiableAt (by simp))
        ((hχ.1.contMDiffAt (χ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
    exact h2
  · obtain ⟨h3, h4⟩ := hm (-w) ⟨le_neg_of_le_neg hw.2, neg_le.1 hw.1⟩
    rw [hs]
    refine ⟨⟨mem_univ _, ?_⟩, h4⟩
    show SurfaceDiagram.flipChart.symm (halfPoint 0 w) ∈ χ.target
    exact (SurfaceDiagram.flipChart_symm_pt (max 0 0) w (le_max_right _ _)) ▸ h3

end MixedLemmas.Skein

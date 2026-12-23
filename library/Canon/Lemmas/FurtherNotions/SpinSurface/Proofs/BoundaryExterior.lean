/-
The boundary of the 2-handlebody of a tube as a result of surgery along the tube.
-/
import Canon.Lemmas.Checks.Proofs.SurgeryBoundary
import Canon.Lemmas.Kirby.TraceGluingBoundary
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting

/-!
# The exterior of a link in the boundary of its 2-handlebody

The boundary of the 4-manifold given by the 4-ball with 2-handles attached along a framed link of
the 3-sphere contains the exterior of the link, as the image of the sphere.

## Main results

* `FurtherNotions.SpinSurface.exists_notMem_closedTube`: the exterior has interior points.
* `FurtherNotions.SpinSurface.exists_isBoundary_isSurgeryExterior`: the oriented boundary of the
  2-handlebody of a tube is a result of surgery along the tube.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Kirby

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ}

/-- A tube of a link leaves a point of the sphere outside its closed part. -/
theorem exists_notMem_closedTube {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (T : Knot.Tube L) : ∃ x, x ∉ T.closedTube := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).2
      zero_le_one
    refine ⟨⟨x, hx⟩, fun h => ?_⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  · refine ⟨T ⟨0, hm⟩ (0, 2), fun h => ?_⟩
    have := T.apply_mem_closedTube_iff.1 h
    norm_num at this

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink}

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Trace (attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **The boundary of a 2-handlebody.**  The boundary of the 2-handlebody of a tube, with the
orientation that has the outward normal first, is a result of surgery along the tube: the map of
the 0-handle is the inclusion of the exterior of the link. -/
theorem exists_isBoundary_isSurgeryExterior
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hW : IsTwoHandlebodyData oW T φ b η) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 4 W
    haveI : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.isManifold_boundary 4 W
    ∃ (oN : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W))
      (γ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → (𝓡∂ 4).boundary W),
      oN.IsBoundary Subtype.val oW ∧ (∀ x ∉ T.openTube, (γ x : W) = b x) ∧
        IsSurgeryExterior L T ((𝓡∂ 4).boundary W) oN γ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨oN, hoN⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 3) hcs oW
  obtain ⟨hg, hη, hgd, hηd, hor⟩ := hW
  have hbd : φ '' Trace.surgeredSphere (attachingMap T) = (𝓡∂ 4).boundary W := by
    rw [← Checks.SurgeryBoundary.boundary_trace T, TopManifold.image_boundary,
      TopManifold.boundary_eq_modelBoundary]
  -- the boundary is the surgered sphere
  let e : (𝓡∂ 4).boundary W ≃ₜ Trace.surgeredSphere (attachingMap T) :=
    ((φ.image (Trace.surgeredSphere (attachingMap T))).trans (Homeomorph.setCongr hbd)).symm
  have he : ∀ w, φ (e w : Trace (attachingMap T)) = (w : W) := fun w => by
    conv_rhs => rw [← e.symm_apply_apply w]
    rfl
  -- the map of the sphere outside the open tube
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∉ T.openTube →
      b x ∈ (𝓡∂ 4).boundary W := fun x hx => by
    rw [← hbd, hg ⟨x, sphere_subset_closedBall x.2⟩]
    refine ⟨_, Or.inl ⟨x, fun i a c hc hac => hx ?_, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, (Complex.arg (a : ℂ), (c : ℂ)),
      ⟨mem_univ _, mem_ball_zero_iff.2 hc⟩, hac⟩
  have hne : Nonempty ((𝓡∂ 4).boundary W) :=
    (Trace.connectedSpace_boundary_attachingMap T).toNonempty.map e.symm
  classical
  let γ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → (𝓡∂ 4).boundary W := fun x =>
    if hx : b x ∈ (𝓡∂ 4).boundary W then ⟨b x, hx⟩ else hne.some
  have hγ : ∀ x, x ∉ T.openTube → (γ x : W) = b x := fun x hx => by
    simp only [γ, dif_pos (hmem x hx)]
  have hsub : ∀ y, y ∉ T.closedTube → y ∉ T.openTube := fun y hy h =>
    hy (interior_subset (T.interior_closedTube ▸ h))
  have hoff : ∀ y, y ∉ T.closedTube →
      (y : EuclideanSpace ℝ (Fin 4)) ∉ ⋃ i, Subtype.val '' T.boundaryTorus i := by
    intro y hy h
    obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 h
    rw [← T.isClosed_closedTube.closure_eq] at hy
    exact hy (frontier_subset_closure
      (T.frontier_closedTube ▸ mem_iUnion.2 ⟨i, Subtype.ext hzy ▸ hz⟩))
  have hball : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∉ T.closedTube →
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) b (closedBall 0 1) (y : EuclideanSpace ℝ (Fin 4)) :=
    fun y hy => hgd _ ⟨sphere_subset_closedBall y.2, hoff y hy⟩
  have hcomp : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∉ T.closedTube →
      ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => b z) y :=
    fun y hy => (hball y hy).1.comp y (contMDiff_coe_sphere y).contMDiffWithinAt
      (fun z _ => sphere_subset_closedBall z.2)
  refine ⟨oN, γ, hoN, hγ, hT, ⟨e, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · apply φ.injective
    rw [he, hγ x hx, ← hg ⟨x, sphere_subset_closedBall x.2⟩]
  · exact (Manifold.contMDiffWithinAt_boundary_iff (m := 3) hcs).2
      ((hcomp x hx).contMDiffWithinAt.congr (fun y hy => hγ y (hsub y hy)) (hγ x (hsub x hx)))
  · have hnhds := T.isClosed_closedTube.isOpen_compl.mem_nhds hx
    refine preservesAt_sphereOrientation_of_ball hoN hor ?_ (hball x hx) ?_ ?_
    · have hcl : IsClosed (⋃ i, Subtype.val '' T.boundaryTorus i :
          Set (EuclideanSpace ℝ (Fin 4))) := by
        rw [← image_iUnion, ← T.frontier_closedTube]
        exact (isClosed_frontier.isCompact.image continuous_subtype_val).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds (hoff x hx)] with y hy hyc
      exact (hgd y ⟨hyc, hy⟩).1
    · refine ((Manifold.contMDiffWithinAt_boundary_iff (m := 3) hcs).2
        (((hcomp x hx).congr_of_eventuallyEq ?_).contMDiffWithinAt
          (s := univ))).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt Filter.univ_mem
      exact Filter.eventually_of_mem hnhds fun y hy => hγ y (hsub y hy)
    · exact Filter.eventually_of_mem hnhds fun y hy => (hγ y (hsub y hy)).symm

end FurtherNotions.SpinSurface

end

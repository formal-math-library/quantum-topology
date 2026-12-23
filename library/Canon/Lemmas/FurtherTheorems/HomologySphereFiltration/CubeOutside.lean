/-
The outside of an embedded open cube in a 3-manifold.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Lemmas.Topology.DiscComplement

/-!
# The outside of an embedded cube

What remains of a 3-manifold outside an embedded open cube is flat along the boundary of the cube,
and connected when the manifold is.

## Main results

* `FurtherTheorems.HomologySphereFiltration.isFlatSideAt_compl_image_openCube`,
  `FurtherTheorems.HomologySphereFiltration.isPreconnected_compl_image_openCube`.
-/

open Set Topology TopManifold Metric

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations

/-- The points of the cube are those of its interior and of the model surface. -/
theorem mem_openCube_iff {x : Space} : x ∈ openCube ↔ x ∈ standardCube ∧ x ∉ modelSurface 0 0 := by
  rw [mem_modelSurface_zero]
  exact ⟨fun h => ⟨⟨h.1.le, h.2.1.le, h.2.2.le⟩, fun h' => h'.2 h⟩,
    fun ⟨h, h'⟩ => by_contra fun hx => h' ⟨h, hx⟩⟩

variable {N : Type} [TopologicalSpace N]

/-- An embedded cube can be read as an embedded ball. -/
theorem exists_ball_reading {i : Space → N} (hi : IsOpenEmbedding i) :
    ∃ b : Space → N, IsOpenEmbedding b ∧ i '' openCube = b '' ball 0 1 ∧
      i '' standardCube = b '' closedBall 0 1 ∧ i '' modelSurface 0 0 = b '' sphere 0 1 := by
  obtain ⟨H, hc, hs⟩ := exists_homeomorph_cube_to_ball
  have key : ∀ (A B : Set Space), (∀ x, x ∈ A ↔ H x ∈ B) → i '' A = (i ∘ H.symm) '' B :=
    fun A B h => by
      rw [image_comp]
      refine congrArg (image i) (Set.ext fun x => ?_)
      rw [h]
      exact ⟨fun h => ⟨H x, h, H.symm_apply_apply x⟩, fun ⟨y, hy, e⟩ => by
        rwa [← e, H.apply_symm_apply]⟩
  refine ⟨i ∘ H.symm, hi.comp H.symm.isOpenEmbedding, key _ _ fun x => ?_, key _ _ hc, key _ _ hs⟩
  rw [mem_openCube_iff, hc, hs, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm,
    mem_ball_zero_iff]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩

variable [T2Space N]

/-- The frontier of what remains outside an embedded open cube. -/
theorem frontier_compl_image_openCube {i : Space → N} (hi : IsOpenEmbedding i) :
    frontier (i '' openCube)ᶜ = i '' modelSurface 0 0 := by
  obtain ⟨b, hb, ho, -, hs⟩ := exists_ball_reading hi
  rw [ho, hs, frontier_compl, (hb.isOpenMap _ isOpen_ball).frontier_eq]
  have hcl : closure (b '' ball 0 1) = b '' closedBall 0 1 := by
    refine subset_antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hb.continuous).isClosed) ?_
    rw [← closure_ball (0 : Space) one_ne_zero]
    exact image_closure_subset_closure_image hb.continuous
  rw [hcl, ← image_sdiff hb.injective, closedBall_sdiff_ball]

/-- What remains outside an embedded open cube is flat at its frontier. -/
theorem isFlatSideAt_compl_image_openCube {i : Space → N} (hi : IsOpenEmbedding i) :
    ∀ y ∈ frontier (i '' openCube)ᶜ, IsFlatSideAt 2 (i '' openCube)ᶜ y := by
  intro y hy
  rw [frontier_compl_image_openCube hi] at hy
  obtain ⟨b, hb, ho, -, hs⟩ := exists_ball_reading hi
  rw [hs] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  refine IsFlatSideAt.of_isOpenEmbedding hb ?_
  rw [ho, preimage_compl, preimage_image_eq _ hb.injective]
  refine isFlatSideAt_compl_ball 2 v ?_
  rw [frontier_compl, frontier_ball _ one_ne_zero]
  exact hv

/-- What remains outside an embedded open cube in a connected space is connected. -/
theorem isPreconnected_compl_image_openCube [PreconnectedSpace N] [LocallyConnectedSpace N]
    {i : Space → N} (hi : IsOpenEmbedding i) : IsPreconnected (i '' openCube)ᶜ := by
  have hfr := frontier_compl_image_openCube hi
  rw [frontier_compl] at hfr
  obtain ⟨b, hb, ho, -, hs⟩ := exists_ball_reading hi
  have hopen : IsOpen (i '' openCube) := ho ▸ hb.isOpenMap _ isOpen_ball
  have h := isPreconnected_compl_iUnion_of_frontier (ι := Unit) (U := fun _ => i '' openCube)
    (fun _ => hopen)
    (fun _ => ho ▸ (convex_ball (0 : Space) 1).isPreconnected.image b hb.continuous.continuousOn)
    (fun _ => by
      rw [hfr, hs]
      refine (isPreconnected_sphere ?_ 0 1).image b hb.continuous.continuousOn
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num)
    (fun _ => by
      rw [iUnion_const]
      exact fun x hx hx' => hx.2 (hopen.interior_eq.symm ▸ hx'))
  rwa [iUnion_const] at h

end FurtherTheorems.HomologySphereFiltration

end

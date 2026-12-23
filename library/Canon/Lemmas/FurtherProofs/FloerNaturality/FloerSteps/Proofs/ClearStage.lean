/-
A stage is moved, keeping its side and its basepoint, so that a given bend is clear of its circles.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesMoved
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends

/-!
# Stages clear of a bend

The ball of a bend off the basepoint of a stage is carried, by a diffeomorphism isotopic to the
identity which keeps the side and the basepoint, into the region of the basepoint. The stage is
moved back by it: then the ball is off the circles and meets the surface in the region of the
basepoint.

## Main results

* `FurtherProofs.FloerNaturality.exists_clearStage`: the stage.
-/

open Set Function Metric Topology Canon Canon.BirthModel FloerAnalysis FloerAnalysis.MOV
open Bridge.Stable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {M : ClosedOrientedManifold 3} {w : M.carrier} {S T : Set M.carrier}

/-- Flows which keep a point carry a set by a diffeomorphism isotopic to the identity which fixes
the point. -/
theorem exists_diffeomorph_of_isFlowMovableKeeping (h : IsFlowMovableKeeping {w} S T) :
    ∃ F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, Manifold.IsSmoothlyIsotopicRefl F ∧ F w = w ∧
      F '' S = T := by
  induction h with
  | refl => exact ⟨.refl (𝓡 3) M.carrier ∞, .refl, rfl, image_id S⟩
  | tail _ hs ih =>
    obtain ⟨F, hF, hw, rfl⟩ := ih
    obtain ⟨φ, Y, -, hφ, hK, rfl⟩ := hs
    have h1 : φ 1 w = w := by simpa using hK 1
    exact ⟨F.trans (hφ.timeDiffeo 1), hF.trans (.of_family (Ψ := hφ.timeDiffeo) hφ.contMDiff
      hφ.map_zero fun _ => rfl), (congrArg (φ 1) hw).trans h1, image_comp (φ 1) F S⟩

/-- **Clearing a bend.** A stage is carried, keeping its side and its basepoint, to one whose
surface meets the ball of a given bend off the basepoint in the region of the basepoint. -/
theorem exists_clearStage {A : Stage M} (hA : IsSide A.side) (hw : A.IsAtPoint w)
    {V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
    (hψ : IsBendChart {w} A.side V ψ) :
    ∃ B : Stage M, Stage.IsCarried A B ∧ B.side = A.side ∧ B.IsAtPoint w ∧
      ∃ m, ∀ x, B.map x ∈ ψ.symm '' closedBall 0 128 → x ∈ connectedComponentIn
        (⋃ j, range (B.diagram.lower j) ∪ range (B.diagram.upper j))ᶜ (B.diagram.w m) := by
  obtain ⟨N, hN⟩ := hA
  have hflat : IsFlatSide A.side := (isFlatSide_lowSide N).of_isFlowMovable hN
  have hP := A.placed
  -- the region of the basepoint
  set L : Set A.diagram.Surface := ⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j)
  have hL : IsCompact L := isCompact_iUnion fun j =>
    (isCompact_range (A.diagram.lower_isSmoothEmbedding j).isEmbedding.continuous).union
      (isCompact_range (A.diagram.upper_isSmoothEmbedding j).isEmbedding.continuous)
  let m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hwm : A.map (A.diagram.w m) = w := by
    have h : A.map (A.diagram.w m) ∈ A.map '' range A.diagram.w :=
      mem_image_of_mem _ (mem_range_self m)
    rwa [hw, mem_singleton_iff] at h
  have : LocallyConnectedSpace A.diagram.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  set R : Set A.diagram.Surface := connectedComponentIn Lᶜ (A.diagram.w m)
  have hR : IsOpen R := hL.isClosed.isOpen_compl.connectedComponentIn
  have hwR : A.diagram.w m ∈ R := mem_connectedComponentIn (by
    have := A.diagram.w_notMem m
    rwa [← iUnion_union_distrib] at this)
  set c := chartAt ℂ (A.diagram.w m)
  obtain ⟨x, hxR, hxw⟩ : ∃ x, x ∈ R ∧ x ≠ A.diagram.w m := by
    have hn : c '' (c.source ∩ R) ∈ 𝓝 (c (A.diagram.w m)) :=
      (c.isOpen_image_of_subset_source (c.open_source.inter hR) inter_subset_left).mem_nhds
        ⟨_, ⟨mem_chart_source ℂ _, hwR⟩, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hne⟩ := ((infinite_of_mem_nhds _ hn).sdiff
      (finite_singleton (c (A.diagram.w m)))).nonempty
    exact ⟨x, hx.2, fun h => hne (congrArg c h)⟩
  obtain ⟨O, hO, hOR⟩ := hP.isEmbedding.isInducing.isOpen_iff.1 hR
  have hq : A.map x ∈ frontier A.side \ {w} := ⟨hP.range_eq ▸ mem_range_self x, fun h =>
    hxw (hP.isEmbedding.injective (h.trans hwm.symm))⟩
  have h0 : (0 : Space) ∈ ψ.target := hψ.2.1 (mem_closedBall_self (by norm_num))
  have hp : ψ.symm 0 ∈ frontier A.side \ {w} :=
    ⟨(mem_frontier_iff_flat hψ.1 (fun z hz => (hψ.2.2.1 z hz).1) (ψ.map_target h0)).2
      (by rw [ψ.right_inv h0]; simp [flat]), disjoint_left.1 hψ.2.2.2.2 (ψ.map_target h0)⟩
  obtain ⟨g, hg, hgx⟩ := exists_isMoveKeeping_apply_eq isClosed_singleton hflat
    ((finite_singleton w).inter_of_right _) hp hq
  obtain ⟨k, hk, hkC, -⟩ := exists_isMoveKeeping_shrink hψ.1 hψ.2.2.2.2
    (by norm_num : (0 : ℝ) ≤ 128) hψ.2.1 (fun z hz => (hψ.2.2.1 z hz).1) (N := g ⁻¹' O)
    ((hO.preimage g.continuous).mem_nhds (by
      show g (ψ.symm 0) ∈ O
      rw [hgx]
      exact show x ∈ A.map ⁻¹' O from hOR.symm ▸ hxR))
  set C : Set M.carrier := ψ.symm '' closedBall 0 128
  set h := k.trans g
  have hh : IsMoveKeeping {w} A.side h := hk.trans hg
  have hCO : h '' C ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hkC (mem_image_of_mem k hz)
  -- the side and the points of the frontier in the ball are moved back together
  set S : Set M.carrier := A.side ∪ C ∩ frontier A.side
  have hS : interior S = A.side := by
    refine Subset.antisymm ?_ (interior_maximal subset_union_left A.isOpen_side)
    refine (interior_mono (union_subset subset_closure
      (inter_subset_right.trans frontier_subset_closure))).trans_eq hflat.interior_closure
  obtain ⟨F, hF, hFw, hFS⟩ := exists_diffeomorph_of_isFlowMovableKeeping (hh.2 S).symm
  have hint : ∀ (e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (B : Set M.carrier),
      e '' interior B = interior (e '' B) := fun e B => e.toHomeomorph.image_interior B
  have hFU : F '' A.side = A.side := by
    conv_lhs => rw [← hh.1, ← hS, hint, hint, hFS, hS]
  have hFo : IsOrientationPreserving M.orientation M.orientation F := by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hF.exists_family
    exact Diffeomorph.ext h1 ▸ isOrientationPreserving_of_family hΨ h0
  refine ⟨A.moved F hFo, Stage.isCarried_moved hFo hF, hFU, hFw ▸ hw.moved hFo, m,
    fun (y : A.diagram.Surface) hy => ?_⟩
  have hyf : A.map y ∈ frontier A.side := hP.range_eq ▸ mem_range_self y
  have hFy : F (A.map y) ∈ frontier A.side := by
    have := mem_image_of_mem F hyf
    rwa [show F '' frontier A.side = frontier (F '' A.side) from
      F.toHomeomorph.image_frontier A.side, hFU] at this
  have hyU : A.map y ∉ A.side := fun h' => (A.isOpen_side.frontier_eq ▸ hyf).2 h'
  obtain ⟨_, ⟨z, hz, rfl⟩, hzF⟩ := hFS.ge (show F (A.map y) ∈ S from .inr ⟨hy, hFy⟩)
  have hzy : h z = A.map y := F.injective hzF
  obtain hz | hz := hz
  · exact absurd (hh.1 ▸ hzy ▸ mem_image_of_mem h hz) hyU
  · show y ∈ R
    rw [← hOR, mem_preimage, ← hzy]
    exact hCO (mem_image_of_mem h hz.1)

end FurtherProofs.FloerNaturality

end

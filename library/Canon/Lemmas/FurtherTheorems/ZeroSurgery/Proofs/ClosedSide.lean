/-
A taut piece as a piece of a closed manifold into which discs retreat.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.KnotFloer.Proofs.Fibred.PairStep
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ClosedPiece
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.SphereBase
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Manifold3.Hierarchy.Proofs.CutCore

/-!
# Pieces carried to a closed manifold

A piece with an edge has a neighbourhood that embeds in the double of its side.  The double
retracts onto the side, so discs retreat there, and if spheres bound balls in the piece, chains of
stages in it have bounded length.  The embedding keeps tautness and the orientation.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_closedSide`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open Canon Canon.Sutured FarFloer.Sutured.TautFlow
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **A taut piece in a good closed manifold.**  A neighbourhood of the side of a taut piece with
sutures on every component of the edge embeds in a closed connected oriented manifold, keeping the
orientation, as one of a taut piece with the same functions into which discs retreat and in which
chains of stages are short. -/
theorem exists_closedSide (o : Manifold.Orientation (𝓡 3) N) {P : Piece N} (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (hne : P.edge.Nonempty) :
    ∃ (N' : Type) (_ : TopologicalSpace N') (_ : T2Space N') (_ : CompactSpace N')
      (_ : ConnectedSpace N') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N')
      (_ : IsManifold (𝓡 3) ∞ N') (o' : Manifold.Orientation (𝓡 3) N') (Q : Piece N')
      (F : N → N') (U : Set N), IsOpen U ∧ P.side ⊆ U ∧ InjOn F U ∧
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x ∧ o.PreservesAt o' F x) ∧
      Q.side = F '' P.side ∧
      (∀ᶠ x in 𝓝ˢ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x) ∧
      Q.IsTaut ∧ Q.HasEdgeSutures ∧ Q.filled = ∅ ∧ Q.side ≠ univ ∧
      Chartwise.DiscsRetreat univ Q.side ∧ ∃ L, ∀ n, Q.HasChain n → n ≤ L := by
  obtain ⟨M, _, _, _, _, _, oM, γ, e₀, hc⟩ :=
    _root_.Sutured.exists_sideCopy o P.isCompactSide P.contMDiff_sign P.transverse
  obtain ⟨D, j, r, hj, hr, hrj, -, hjs, hconn⟩ := exists_retract_closed oM.toOther
  have hinj : Injective e₀ := hc.isEmbedding.injective
  let E : M ≃ₜ ↥P.side := hc.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hc.range_eq)
  have : ConnectedSpace ↥P.side := isConnected_iff_connectedSpace.1 P.isConnected
  have : ConnectedSpace M := E.symm.surjective.connectedSpace E.symm.continuous
  have hbd : ((𝓡∂ 3).boundary M).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx, -⟩ := hc.image_boundary.ge hy
    exact ⟨x, hx⟩
  have : ConnectedSpace D.carrier := hconn inferInstance hbd
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hbij : ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      Injective L → Bijective L := fun L h => ⟨h, L.toLinearMap.injective_iff_surjective.1 h⟩
  -- the inverse of the copy on the open piece
  set inv : N → M := invFun e₀
  have hinv : ∀ x, inv (e₀ x) = x := leftInverse_invFun hinj
  have hpos : ∀ y, 0 < P.height y → e₀ (inv y) = y ∧ (𝓡∂ 3).IsInteriorPoint (inv y) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hc.range_eq.ge (show y ∈ {y | 0 ≤ P.height y} from hy.le)
    refine ⟨by rw [hinv], ?_⟩
    rw [hinv]
    exact ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx =>
      hy.ne' (hc.image_boundary.le (mem_image_of_mem e₀ hx))
  have hinvd : ∀ y, 0 < P.height y → IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ inv y := by
    intro y hy
    obtain ⟨hey, hint⟩ := hpos y hy
    have hl : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e₀ (inv y) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
        (Eventually.of_forall fun z => hc.contMDiff z)
        (hbij _ (hc.injective_mfderiv _))
    refine ⟨hl.localInverse, ?_, fun z hz =>
      (congrArg inv (hl.localInverse_right_inv hz).symm).trans (hinv _)⟩
    have h := hl.localInverse_mem_source
    rwa [hey] at h
  -- a push of the side into the open piece
  obtain ⟨δ₁, hδ₁, hdiff⟩ := P.isCompactSide.exists_diffeomorph_sub
  obtain ⟨δ₂, hδ₂, hshrink⟩ := P.isCompactSide.exists_shrink
  set ε := min δ₁ δ₂
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  obtain ⟨Φ, hΦ⟩ := hdiff ε hε.le (min_le_left _ _)
  have hΦle : ∀ x, 0 ≤ P.height (Φ x) ↔ ε ≤ P.height x := fun x => by
    rw [le_iff_lt_or_eq, eq_comm, (hΦ x).1, (hΦ x).2, le_iff_lt_or_eq, sub_pos, sub_eq_zero,
      @eq_comm _ ε]
  have hTε : ∀ y, ε ≤ P.height (Φ.symm y) ↔ 0 ≤ P.height y := fun y => by
    rw [← hΦle, Φ.apply_symm_apply]
  set F : N → D.carrier := fun y => j (inv (Φ.symm y))
  set U : Opens N := ⟨{y | 0 < P.height (Φ.symm y)},
    isOpen_lt continuous_const (P.continuous_height.comp Φ.symm.continuous)⟩
  have hPU : P.side ⊆ U := fun y hy => hε.trans_le ((hTε y).2 hy)
  have hjd : ∀ x, (𝓡∂ 3).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ j x :=
    fun x hx => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
      (by
        filter_upwards [((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hx] with z hz
        exact (hjs z hz).1)
      (hjs x hx).2.bijective
  have hFd : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy =>
    ((Φ.symm.isLocalDiffeomorph y).comp _ _ (hinvd _ hy)).comp _ _ (hjd _ (hpos _ hy).2)
  set κ : U → D.carrier := fun y => F y
  have hκd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ κ := fun y =>
    (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U y).comp _ _ (hFd y y.2)
  have hκi : Injective κ := fun a b hab => by
    have h := congrArg e₀ (hj.injective hab)
    rw [(hpos _ a.2).1, (hpos _ b.2).1] at h
    exact Subtype.ext (Φ.symm.injective h)
  have hκe : IsOpenEmbedding κ :=
    .of_continuous_injective_isOpenMap hκd.contMDiff.continuous hκi hκd.isOpenMap
  obtain ⟨Q, hQf, hQside, hQnear⟩ := exists_piece_image (P := P) U hPU hκd hκe
  have hside : Q.side = F '' P.side := by
    rw [hQside]
    exact Subset.antisymm (image_subset_iff.2 fun y hy => mem_image_of_mem F hy)
      (image_subset_iff.2 fun y hy => ⟨⟨y, hPU hy⟩, hy, rfl⟩)
  have hat : ∀ x ∈ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x := fun x hx =>
    (hQnear ⟨x, hPU hx⟩ hx).self_of_nhds
  have hnear : ∀ᶠ x in 𝓝ˢ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x :=
    eventually_nhdsSet_iff_forall.2 fun x hx => by
      rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hPU hx⟩]
      exact eventually_map.2 (hQnear ⟨x, hPU hx⟩ hx)
  have hFc : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x := fun x hx => (hFd x hx).contMDiffAt
  have hedge : ∀ x ∈ P.edge, F x ∈ Q.edge := fun x hx =>
    (hat x (show P.height x = 0 from hx).ge).1.trans hx
  have hU : (U : Set N) = Φ '' {y | 0 < P.height y} := by
    ext y
    exact ⟨fun hy => ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩, by
      rintro ⟨x, hx, rfl⟩
      show 0 < P.height (Φ.symm (Φ x))
      rwa [Φ.symm_apply_apply]⟩
  have hUc : IsConnected (U : Set N) := hU ▸
    (FarFloer.FibredDetection.isPathConnected_openSide P).isConnected.image _
      Φ.continuous.continuousOn
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 3) D.carrier,
      ∀ x ∈ (U : Set N), o.PreservesAt o' F x :=
    (o.forall_preservesAt_or_forall_neg (Manifold.Orientation.ofOther D.orientation)
      (n := ∞) (by simp) hUc.isPreconnected hFd).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  refine ⟨D.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o', Q, F, U, U.isOpen, hPU, fun a ha b hb hab =>
      congrArg Subtype.val (hκi (show κ ⟨a, ha⟩ = κ ⟨b, hb⟩ from hab)),
    fun x hx => ⟨hFd x hx, ho' x hx⟩, hside, hnear, ?_, ?_, hQf, ?_, ?_, ?_⟩
  · exact hP.image (ι := F) U.isOpen hPU hκe (fun x hx => (hFc x hx).contMDiffWithinAt)
      (fun x hx => ((hFd x hx).mfderivToContinuousLinearEquiv (by simp)).bijective) hside
      fun x hx => by
        rw [(hat x (show P.height x = 0 from hx).ge).2]
        exact ⟨Iff.rfl, Iff.rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hside.le (show y ∈ Q.side from (show Q.height y = 0 from hy).ge)
    have hx0 : x ∈ P.edge := (hat x hx).1.symm.trans hy
    obtain ⟨s, hs, hs0⟩ := hE x hx0
    refine ⟨F s, ?_, hedge s hs0.1, (hat s (show P.height s = 0 from hs0.1).ge).2.trans hs0.2⟩
    have hcon : ContinuousOn F (connectedComponentIn P.edge x) := fun z hz =>
      have hz' : P.height z = 0 := connectedComponentIn_subset P.edge x hz
      (hFc z (hPU hz'.ge)).continuousAt.continuousWithinAt
    refine (isPreconnected_connectedComponentIn.image F hcon).subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn hx0)) ?_ (mem_image_of_mem F hs)
    rintro _ ⟨z, hz, rfl⟩
    exact hedge z (connectedComponentIn_subset _ _ hz)
  · intro hu
    obtain ⟨x, hx⟩ := hbd
    obtain ⟨y, hy, hyx⟩ := hside.le (hu.ge (mem_univ (j x)))
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (hj.injective hyx ▸ (hpos _ (hPU hy)).2) hx
  · intro f hf _ hfS
    have hrim : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∃ u, ε ≤ P.height u ∧ f z = j (inv u) := by
      intro z hz
      obtain ⟨y, hy, hyz⟩ := hside.le (hfS hz)
      exact ⟨Φ.symm y, (hTε y).2 hy, hyz.symm⟩
    obtain ⟨g, hg, hgε, hge⟩ := discsRetreat_of_isShrinkHeight
      (hshrink ε hε.le (min_le_right _ _)) (fun z => e₀ (r (f z)))
      ((hc.contMDiff.continuous.comp hr).comp_continuousOn hf)
      (fun z _ => hc.range_eq.le (mem_range_self _)) fun z hz => by
        obtain ⟨u, hu, huz⟩ := hrim z hz
        show ε ≤ P.height (e₀ (r (f z)))
        rw [huz, hrj, (hpos u (hε.trans_le hu)).1]
        exact hu
    have hback : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e₀ (inv (g z)) = g z := fun z hz =>
      (hpos _ (hε.trans_le (hgε hz))).1
    refine ⟨fun z => j (inv (g z)), hj.continuous.comp_continuousOn
      (hc.isEmbedding.isInducing.continuousOn_iff.2 (hg.congr hback)), fun z hz => ?_,
      fun z hz => ?_⟩
    · refine hside.ge ⟨Φ (g z), (hΦle _).2 (hgε hz), ?_⟩
      show j (inv (Φ.symm (Φ (g z)))) = _
      rw [Φ.symm_apply_apply]
    · obtain ⟨u, -, huz⟩ := hrim z hz
      show j (inv (g z)) = f z
      rw [hge hz, hinv, huz, hrj]
  · let θ : {y | 0 < P.height y} ≃ₜ U :=
      (Φ.toHomeomorph.image _).trans (Homeomorph.setCongr hU.symm)
    have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hUc
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) U
    obtain ⟨L, hL⟩ := exists_forall_length_le_image
      (Chartwise.spheresBoundBalls_of_isIrreducible (o.restrictOpens U).toOther ⊤
        ((Chartwise.SpheresBoundBalls.isIrreducible o.toOther P.isCompactSide.isOpen_pos
          hP.spheresBoundBalls).of_homeomorph (θ.trans (Homeomorph.Set.univ U).symm)))
      hκd hκe (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' P.isCompact_side
        (by simpa using hPU))
    exact ⟨L, fun n ⟨s, g, hs, hsQ⟩ => hL s g n hs (hsQ.trans hQside.le)⟩

end FurtherTheorems.ZeroSurgery

end

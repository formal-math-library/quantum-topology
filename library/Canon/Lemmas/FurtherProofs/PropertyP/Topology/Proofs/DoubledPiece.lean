/-
A taut piece as a piece of the double of its side.
-/
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ChainsImage
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.PieceImage
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.Opens
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context

/-!
# A taut piece in the double of its side

The double of the side of a piece retracts onto the side, so discs retreat into it there.  If the
piece is taut, spheres bound balls in its interior, so chains of stages in it are bounded.

## Main results

* `FurtherProofs.PropertyP.exists_taut_image`: images of taut pieces under embeddings.
* `FurtherProofs.PropertyP.exists_image_double`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace Canon Canon.Sutured Canon.Chartwise
  FarFloer.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {P : Piece M}

/-- **Images of taut pieces.**  A map that embeds a neighbourhood of the side of a taut piece
carries it to a taut piece with nothing to fill and the same functions on the side. -/
theorem exists_taut_image {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    {F : M → N} {U : Opens M} (hP : P.IsTaut) (hPU : P.side ⊆ U) (hF : InjOn F U)
    (hFd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    ∃ Q : Piece N, Q.IsTaut ∧ Q.filled = ∅ ∧ Q.side = F '' P.side ∧
      ∀ x ∈ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x := by
  have hκd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : U => F y := fun y =>
    (Manifold.isLocalDiffeomorph_subtype_val U y).comp _ _ (hFd y y.2)
  have hκe : IsOpenEmbedding fun y : U => F y :=
    .of_continuous_injective_isOpenMap hκd.contMDiff.continuous
      (fun y y' h => Subtype.ext (hF y.2 y'.2 h)) hκd.isOpenMap
  obtain ⟨Q, hQf, hQside, hQnear⟩ := TautFlow.exists_piece_image (P := P) U hPU hκd hκe
  have hQF : Q.side = F '' P.side := hQside.trans (Subset.antisymm
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, hPU hy⟩, hy, rfl⟩))
  have hQP : ∀ x ∈ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x := fun x hx =>
    (hQnear ⟨x, hPU hx⟩ hx).self_of_nhds
  refine ⟨Q, hP.image (ι := F) U.2 hPU hκe (fun x hx => (hFd x hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx => ((hFd x hx).mfderivToContinuousLinearEquiv (by simp)).bijective) hQF
    fun x hx => ?_, hQf, hQF, hQP⟩
  rw [(hQP x (Eq.ge hx)).2]
  exact ⟨.rfl, .rfl⟩

/-- **A taut piece in the double of its side.**  The piece has an image in a closed connected
oriented manifold into which discs retreat, and there chains of stages in it are bounded. -/
theorem exists_image_double (o : Manifold.Orientation (𝓡 3) M) (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (hne : P.edge.Nonempty) :
    ∃ (Q : PlacedPiece) (F : M → Q.space) (U : Set M), ConnectedSpace Q.space ∧
      Nonempty (Manifold.Orientation (𝓡 3) Q.space) ∧ IsOpen U ∧ P.side ⊆ U ∧ InjOn F U ∧
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) ∧ Q.piece.side = F '' P.side ∧
      (∀ x ∈ P.side, Q.piece.height (F x) = P.height x ∧ Q.piece.sign (F x) = P.sign x) ∧
      Q.piece.IsTaut ∧ Q.piece.HasEdgeSutures ∧ Q.piece.filled = ∅ ∧ Q.piece.side ≠ univ ∧
      DiscsRetreat univ Q.piece.side ∧ ∃ L, ∀ n, Q.piece.HasChain n → n ≤ L := by
  have H : Manifold.RegularZero 3 P.height := ⟨P.isCompactSide.contMDiff, P.isCompactSide.regular⟩
  obtain ⟨oD, -⟩ := H.exists_orientation o
  obtain ⟨x₀, hx₀⟩ := hne
  let p₀ : H.Double := H.point x₀ 0 (by rw [show P.height x₀ = 0 from hx₀, zero_pow two_ne_zero])
  -- a push of the side into the open piece
  obtain ⟨δ₁, hδ₁, hdiff⟩ := P.isCompactSide.exists_diffeomorph_sub
  obtain ⟨δ₂, hδ₂, hshrink⟩ := P.isCompactSide.exists_shrink
  set ε := min δ₁ δ₂
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  obtain ⟨Φ, hΦ⟩ := hdiff ε hε.le (min_le_left _ _)
  have hΦle : ∀ x, Φ x ∈ P.side ↔ ε ≤ P.height x := fun x => by
    show 0 ≤ P.height (Φ x) ↔ _
    rw [le_iff_lt_or_eq, eq_comm, (hΦ x).1, (hΦ x).2, le_iff_lt_or_eq, sub_pos, sub_eq_zero,
      @eq_comm _ ε]
  have hside : ∀ y, ε ≤ P.height (Φ.symm y) ↔ y ∈ P.side := fun y => by
    rw [← hΦle, Φ.apply_symm_apply]
  -- the embedding of a neighbourhood of the piece
  let U : Opens M := ⟨{y | 0 < P.height (Φ.symm y)},
    isOpen_lt continuous_const (P.continuous_height.comp Φ.symm.continuous)⟩
  have hPU : P.side ⊆ U := fun y hy => hε.trans_le ((hside y).2 hy)
  let F : M → H.Double := fun y =>
    if hy : 0 < P.height (Φ.symm y) then H.sheet ⟨Φ.symm y, hy⟩ else p₀
  have hF : ∀ y (hy : y ∈ U), F y = H.sheet ⟨Φ.symm y, hy⟩ := fun y hy => dif_pos hy
  have hsheet : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H.sheet := fun p =>
    (H.upperDiffeomorph.symm.isLocalDiffeomorph p).comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val H.upperSheet _)
  have hκd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : U => F y := by
    rw [show (fun y : U => F y) = H.sheet ∘ fun y : U => ⟨Φ.symm y, y.2⟩ from
      funext fun y => hF y y.2]
    exact fun y => ((Manifold.isLocalDiffeomorph_codRestrict_opens (fun x : U =>
      (Manifold.isLocalDiffeomorph_subtype_val U x).comp (𝓡 3) M (Φ.symm.isLocalDiffeomorph x))
        H.posRegion fun y => y.2) y).comp _ _ (hsheet _)
  have hFd : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (Manifold.isLocalDiffeomorph_subtype_val U ⟨y, hy⟩)
      (hκd ⟨y, hy⟩)
  have hproj : ∀ y ∈ U, H.proj (F y) = Φ.symm y := fun y hy => by
    rw [hF y hy]
    rfl
  have hFi : InjOn F U := fun y hy y' hy' h =>
    Φ.symm.injective ((hproj y hy).symm.trans ((congrArg H.proj h).trans (hproj y' hy')))
  obtain ⟨Q, hQt, hQf, hQF, hQP⟩ := exists_taut_image hP hPU hFi hFd
  have hes : P.edge ⊆ P.side := fun x hx => Eq.ge hx
  refine ⟨⟨H.Double, Q⟩, F, U, connectedSpace_double H P.isConnected ⟨x₀, hx₀⟩, ⟨oD⟩, U.2, hPU, hFi,
    hFd, hQF, hQP, hQt, ?_, hQf, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hQF.le (Eq.ge hy)
    have hedge : ∀ z ∈ P.edge, F z ∈ Q.edge := fun z hz => (hQP z (hes hz)).1.trans hz
    have hxe : x ∈ P.edge := (hQP x hx).1.symm.trans hy
    obtain ⟨z, hz, hzs⟩ := hE x hxe
    refine ⟨F z, ?_, hedge z hzs.1, (hQP z (hes hzs.1)).2.trans hzs.2⟩
    refine (isPreconnected_connectedComponentIn.image F fun w hw => (hFd w (hPU (hes
      (connectedComponentIn_subset _ _ hw)))).contMDiffAt.continuousAt.continuousWithinAt
        ).subset_connectedComponentIn (mem_image_of_mem F (mem_connectedComponentIn hxe)) ?_
      (mem_image_of_mem F hz)
    rintro _ ⟨w, hw, rfl⟩
    exact hedge w (connectedComponentIn_subset _ _ hw)
  · intro h
    obtain ⟨y, hy, hyp⟩ := hQF.le (h.ge (mem_univ p₀))
    have h1 := hproj y (hPU hy)
    rw [hyp] at h1
    exact (show 0 < P.height (Φ.symm y) from hPU hy).ne' (h1 ▸ hx₀ : P.height (Φ.symm y) = 0)
  · intro f hf _ hfS
    have hr : DiscsRetreat P.side {x | Φ x ∈ P.side} :=
      P.isCompactSide.discsRetreat_of_open (P.isCompactSide.comp_diffeomorph Φ)
        (fun x hx => hε.trans_le ((hΦle x).1 hx)) (by
          simpa only [comp_apply, (hΦ _).1, sub_pos] using IsShrinkHeight.discsRetreat
            (hshrink ε hε.le (min_le_right _ _)))
    obtain ⟨g, hg, hgΦ, hge⟩ := hr (fun z => H.proj (f z))
      (H.contMDiff_proj.continuous.comp_continuousOn hf)
      (fun z _ => (sq_nonneg _).trans_eq (H.height_sq (f z))) fun z hz => by
        obtain ⟨y, hy, hyz⟩ := hQF.le (hfS hz)
        show Φ (H.proj (f z)) ∈ P.side
        rwa [← hyz, hproj y (hPU hy), Φ.apply_symm_apply]
    refine ⟨fun z => F (Φ (g z)), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · exact ((hFd _ (hPU (hgΦ hz))).contMDiffAt.continuousAt.comp
        Φ.continuous.continuousAt).comp_continuousWithinAt (hg z hz)
    · exact hQF.ge (mem_image_of_mem F (hgΦ hz))
    · obtain ⟨y, hy, hyz⟩ := hQF.le (hfS hz)
      show F (Φ (g z)) = f z
      rw [show g z = H.proj (f z) from hge hz, ← hyz, hproj y (hPU hy), Φ.apply_symm_apply]
  · have : Nonempty H.posRegion := ⟨⟨Φ.symm x₀, hPU (hes hx₀)⟩⟩
    have : ConnectedSpace H.posRegion := isConnected_iff_connectedSpace.1
      ⟨⟨Φ.symm x₀, hPU (hes hx₀)⟩, WaldhausenSphere.isPreconnected_pos P.isCompactSide.contMDiff
        P.isCompactSide.regular P.isConnected.isPreconnected⟩
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
    have := H.posRegion.isOpen.locallyCompactSpace
    have hC : IsCompact (Subtype.val ⁻¹' {x | ε ≤ P.height x} : Set H.posRegion) :=
      IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        (isClosed_le continuous_const P.continuous_height).isCompact
        fun x hx => ⟨⟨x, hε.trans_le hx⟩, rfl⟩
    obtain ⟨L, hL⟩ := TautFlow.exists_forall_length_le_image
      (FloerLinks.Detection.spheresBoundBalls_univ_opens (W := H.posRegion) hP.1) hsheet
      (.of_continuous_injective_isOpenMap hsheet.contMDiff.continuous (fun p q h =>
        Subtype.ext (congrArg H.proj h)) hsheet.isOpenMap) hC
    refine ⟨L, fun n ⟨s, g, hs, hsQ⟩ => hL s g n hs (hsQ.trans (hQF.le.trans ?_))⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨Φ.symm y, hPU hy⟩, (hside y).2 hy, (hF y (hPU hy)).symm⟩

end FurtherProofs.PropertyP

end

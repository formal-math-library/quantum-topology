/-
Visible fibres outside copies of taut pieces of any closed three-manifold.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.NoChain
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubledPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Visible
import Canon.Sutured.Floer.Proofs.Product.OppositeDescent

/-!
# Taut pieces of closed three-manifolds

A taut piece with sutures on every component of its edge has, in the double of its side, a hierarchy
that ends in pieces of the three-sphere.  Its sheets come in pairs whose classes are opposite on the
edge.  So a fibre is visible if the map turns outside copies of such pieces.

## Main results

* `FurtherProofs.PropertyP.IsMappedCopy.exists_image`: copies of a piece are copies of its images.
* `FurtherProofs.PropertyP.IsVisibility.passesOver`
* `FurtherProofs.PropertyP.IsVisibility.holdsOver_of_isTaut`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured Canon.Chartwise FarFloer.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

section Image

variable {M M' N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} {E : N → ℂ} {P : Piece M} {Q : Piece M'}
  {W : TopologicalSpace.Opens M} {j : W → N} {a : ℝ}

/-- **Images of pieces.**  A copy of a piece is a copy of its image under an embedding. -/
theorem IsMappedCopy.exists_image (H : IsMappedCopy P W j a h E) {F : M → M'} {U : Set M}
    (hU : IsOpen U) (hPU : P.side ⊆ U) (hF : InjOn F U)
    (hFd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) (hside : Q.side = F '' P.side)
    (hPQ : ∀ x ∈ P.side, Q.height (F x) = P.height x ∧ Q.sign (F x) = P.sign x) :
    ∃ (W' : TopologicalSpace.Opens M') (j' : W' → N), IsMappedCopy Q W' j' a h E ∧
      {y | 0 ≤ h y} ∩ range j ⊆ range j' := by
  obtain ⟨x₀, -⟩ := P.isConnected.nonempty
  have : Nonempty M := ⟨x₀⟩
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩ ⊓ W
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (fun x hx => hFd x hx.1) (hF.mono inter_subset_left) V.isOpen
  have hleft : ∀ x ∈ V, Φ.symm (F x) = x := fun x hx => hΦ ▸ Φ.left_inv (hΦs.ge hx)
  let W' : TopologicalSpace.Opens M' := ⟨F '' V, hΦt ▸ Φ.open_target⟩
  have hW' : ∀ y : W', Φ.symm y ∈ V ∧ F (Φ.symm y) = y := by
    rintro ⟨_, x, hx, rfl⟩
    rw [hleft x hx]
    exact ⟨hx, rfl⟩
  let j' : W' → N := fun y => j ⟨Φ.symm y, (hW' y).1.2⟩
  have hj' : ∀ (x : M) (hx : x ∈ V), j' ⟨F x, x, hx, rfl⟩ = j ⟨x, hx.2⟩ := fun x hx =>
    congrArg j (Subtype.ext (hleft x hx))
  have hQP : ∀ x ∈ V, F x ∈ Q.side ↔ x ∈ P.side := fun x hx => by
    rw [hside]
    exact ⟨fun ⟨z, hz, hzx⟩ => hF (hPU hz) hx.1 hzx ▸ hz, fun h => mem_image_of_mem F h⟩
  refine ⟨W', j', ⟨?_, ?_, ?_, H.sq_eq_one, ?_, ?_⟩, ?_⟩
  · rw [hside]
    exact image_mono fun x hx => ⟨hPU hx, H.side_subset hx⟩
  · rintro ⟨_, x, hx, rfl⟩
    let Fr : V → W' := fun x => ⟨F x, x, x.2, rfl⟩
    have h1 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Fr :=
      Manifold.isLocalDiffeomorph_codRestrict_opens (fun x : V =>
        (Manifold.isLocalDiffeomorph_subtype_val V x).comp (𝓡 3) M' (hFd x x.2.1)) W' _
    let ι : V → W := fun x => ⟨x, x.2.2⟩
    have hι : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι ⟨x, hx⟩ :=
      IsLocalDiffeomorphAt.of_comp_left (continuous_subtype_val.subtype_mk _).continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val W (ι ⟨x, hx⟩))
        (Manifold.isLocalDiffeomorph_subtype_val V ⟨x, hx⟩)
    have h2 : j' ∘ Fr = j ∘ ι := funext fun x => hj' x x.2
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (h1 ⟨x, hx⟩)
      (h2 ▸ hι.comp (𝓡 3) N (H.isLocalDiffeomorph (ι ⟨x, hx⟩)))
  · intro y y' hyy
    have h1 := congrArg (fun x : W => F x) (H.injective hyy)
    exact Subtype.ext ((hW' y).2.symm.trans (h1.trans (hW' y').2))
  · rintro ⟨_, x, hx, rfl⟩
    rw [hj' x hx, hQP x hx]
    exact H.nonneg_iff _
  · rintro ⟨_, x, hx, rfl⟩ hQx
    have hxP : x ∈ P.side := (hQP x hx).1 (Eq.ge hQx)
    rw [hj' x hx, (hPQ x hxP).2]
    exact H.sign_iff ⟨x, hx.2⟩ ((hPQ x hxP).1.symm.trans hQx)
  · rintro _ ⟨hy, x, rfl⟩
    have hx := (H.nonneg_iff x).1 hy
    exact ⟨⟨F x, x, ⟨hPU hx, x.2⟩, rfl⟩, hj' x ⟨hPU hx, x.2⟩⟩

/-- The property passes over a piece if it passes over an image of it. -/
theorem PassesOver.of_image {V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop}
    {P Q : PlacedPiece} (H : PassesOver V Q) (hE : P.piece.HasEdgeSutures)
    (hs : P.piece.sutures.Nonempty) {F : P.space → Q.space} {U : Set P.space} (hU : IsOpen U)
    (hPU : P.piece.side ⊆ U) (hF : InjOn F U)
    (hFd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x)
    (hside : Q.piece.side = F '' P.piece.side) (hPQ : ∀ x ∈ P.piece.side,
      Q.piece.height (F x) = P.piece.height x ∧ Q.piece.sign (F x) = P.piece.sign x) :
    PassesOver V P := by
  refine ⟨hE, hs, fun S hS h => ?_⟩
  intro N _ _ _ _ _ _ o g a b E HE hc
  refine H.holdsOver_insert S hS h N o g a b E HE fun y hy => ?_
  obtain ⟨R, hR, W, j, a, Hj, hyj⟩ := hc y hy
  rcases hR with rfl | hR
  · obtain ⟨W', j', Hj', h1⟩ := Hj.exists_image hU hPU hF hFd hside hPQ
    exact ⟨Q, mem_insert _ _, W', j', a, Hj', h1 ⟨hy, hyj⟩⟩
  · exact ⟨R, mem_insert_of_mem _ hR, W, j, a, Hj, hyj⟩

end Image

section Pieces

variable {V : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
    (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {P : Piece M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The edge of a piece with a sheet that is not zero has sutures if every component has. -/
private theorem nonempty_sutures {φ : M → ℂ} (hE : P.HasEdgeSutures) (hφ : IsGoodSheet P φ)
    (hn : ¬ IsNullSheet P φ) : P.sutures.Nonempty := by
  obtain ⟨x, hx⟩ : (P.sheet φ).Nonempty := by
    refine nonempty_iff_ne_empty.2 fun h0 => hn (hφ.1.isNullSheet_iff.2 ?_)
    simpa [h0] using hφ.1.hasLiftOn_sheetClass
  obtain ⟨y, -, hy⟩ := hφ.2.1 x hx
  exact (hE y hy).mono inter_subset_right

/-- Visible fibres pass over taut pieces into which discs retreat and in which chains of stages are
bounded. -/
private theorem IsVisibility.passesOver_of_discsRetreat (hV : IsVisibility V) [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hf : P.filled = ∅)
    (hne : P.side ≠ univ) (hr : DiscsRetreat univ P.side) (hL : ∃ L, ∀ n, P.HasChain n → n ≤ L) :
    PassesOver V ⟨M, P⟩ := by
  refine property_of_oppositeDescent o.toOther (C := fun P => PassesOver V ⟨M, P⟩)
    (fun P hP hE hf hne hr hno => ?_) (fun P φ ψ hP hE hf hg hg' hr hr' hn hn' hl hC => ?_)
    hP hE hf hne hr hL
  · -- a piece without stages is one of the three-sphere
    obtain ⟨⟨o', F, U, hU, hPU, hF, hFd⟩, hc⟩ :=
      TautFlow.embedsInSphereThree_of_noChain o.toOther hP hne hr hno
    obtain ⟨z, hz⟩ := hc.nonempty
    have hs : P.sutures.Nonempty := (hE z hz).mono inter_subset_right
    have ⟨x, hx, hxs⟩ := hs
    obtain ⟨Q, hQt, hQf, hside, hPQ⟩ := exists_taut_image (U := ⟨U, hU⟩) hP hPU hF
      fun x hx => (hFd x hx).1
    have hedge : Q.edge = F '' P.edge := by
      refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 fun x hx =>
        (hPQ x (Eq.ge hx)).1.trans hx)
      obtain ⟨x, hx, rfl⟩ := hside.le (Eq.ge hy)
      exact ⟨x, (hPQ x hx).1.symm.trans hy, rfl⟩
    have hQE : IsConnected Q.edge := hedge ▸ hc.image F fun x hx =>
      (hFd x (hPU (Eq.ge hx))).1.contMDiffAt.continuousAt.continuousWithinAt
    exact (hV.isInductive.passesOver hQt hQE ⟨F x, hedge.ge ⟨x, hx, rfl⟩,
      (hPQ x (Eq.ge hx)).2.trans hxs⟩ hQf).of_image (P := ⟨M, P⟩) hE hs hU hPU hF
        (fun x hx => (hFd x hx).1) hside hPQ
  · obtain ⟨w, -, hw⟩ := hg.1.exists_isAdmissibleWidth one_pos
    obtain ⟨w', -, hw'⟩ := hg'.1.exists_isAdmissibleWidth one_pos
    have hs := nonempty_sutures hE hg hn
    have hC' : ∀ Q ∈ PlacedPiece.children ⟨M, P⟩ φ w ∪ PlacedPiece.children ⟨M, P⟩ ψ w',
        PassesOver V Q := by
      rintro _ (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
      exacts [(hC Q (.inl ⟨w, hQ⟩)).2.2, (hC Q (.inr ⟨w', hQ⟩)).2.2]
    refine ⟨hE, hs, fun S hS h => ?_⟩
    intro N _ _ _ _ _ _ o g a b E H hc
    obtain ⟨θ, hθ, hθφ⟩ := hl
    have hD := H.hasDoubles o hc (by
        rintro Q (rfl | hQ)
        exacts [⟨hE, hs⟩, hS Q hQ]) ⟨hg.1, hr⟩ ⟨hg'.1, hr'⟩ P.isCompact_edge.isClosed subset_rfl
      ⟨θ, hθ, fun x hx => ?_⟩ (B := {x | 0 < g x}) (.inr subset_rfl) hw hw' fun Q hQ =>
        (hC' Q hQ).hasEdgeSutures
    · rw [union_assoc] at hD
      exact hV.of_hasDoubles o H.toIsOddFibre hD (h.union hS hC')
    · have h1 := congrArg ((↑) : Circle → ℂ) (hθφ x hx)
      rwa [Circle.coe_exp, Circle.coe_mul, coe_sheetClass (hg.1.norm_eq_one x (Eq.ge hx)),
        coe_sheetClass (hg'.1.norm_eq_one x (Eq.ge hx))] at h1

/-- **Visible fibres pass over taut pieces** of a closed oriented three-manifold, with sutures on
every component of the edge. -/
theorem IsVisibility.passesOver (hV : IsVisibility V) (o : Manifold.Orientation (𝓡 3) M)
    (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hne : P.edge.Nonempty) : PassesOver V ⟨M, P⟩ := by
  obtain ⟨Q, F, U, _, ⟨oQ⟩, hU, hPU, hF, hFd, hside, hPQ, hQ, hQE, hQf, hQne, hr, hL⟩ :=
    exists_image_double o hP hE hne
  obtain ⟨x, hx⟩ := hne
  exact (hV.passesOver_of_discsRetreat oQ hQ hQE hQf hQne hr hL).of_image (P := ⟨M, P⟩) hE
    ((hE x hx).mono inter_subset_right) hU hPU hF hFd hside hPQ

/-- **Visible fibres outside taut pieces.**  The fibre of a map that turns outside copies of such
pieces is visible. -/
theorem IsVisibility.holdsOver_of_isTaut (hV : IsVisibility V) {S : Set PlacedPiece}
    (hS : ∀ P ∈ S, Nonempty (Manifold.Orientation (𝓡 3) P.space) ∧ P.piece.IsTaut ∧
      P.piece.HasEdgeSutures ∧ P.piece.edge.Nonempty) : HoldsOver V S := by
  have h := HoldsOver.union (S := ∅) (A := S) (by simp) hV.toIsFibreProperty.holdsOver_empty
    fun P hP => by
      obtain ⟨⟨o⟩, h1, h2, h3⟩ := hS P hP
      exact hV.passesOver o h1 h2 h3
  rwa [empty_union] at h

end Pieces

end FurtherProofs.PropertyP

end

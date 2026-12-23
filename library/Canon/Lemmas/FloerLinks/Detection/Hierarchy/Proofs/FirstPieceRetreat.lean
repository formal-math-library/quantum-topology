/-
Lemmas only: discs of a link complement retreat into the children of the exterior.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceTaut
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.SheetInjective

/-!
# Discs retreat into the first piece of a link

The complement of the link retracts to the exterior along the rays of the tubes.  In the exterior
of a link of several components the sheet is injective on fundamental groups when its children
are taut with sutures, as no parallel bounds a disc.  So discs retreat from the complement into
each child.

## Main results

* `FloerLinks.Detection.IsLinkExterior.exists_retraction`
* `FloerLinks.Detection.IsLinkExterior.discsRetreat`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A point of the complement is at a nonzero place of a tube, if in one. -/
theorem snd_ne_zero (hX : IsLinkExterior L τ E φ) {i : Fin n} {p : Circle × ℂ}
    (h : τ i p ∈ (L.complement : Set SphereThree)) : p.2 ≠ 0 := fun h0 => by
  obtain ⟨z, w⟩ := p
  obtain rfl : w = 0 := h0
  obtain ⟨t, ht⟩ := (hX.range_core i).subset (mem_range_self z)
  exact (L.mem_complement _).1 h i t ht

/-- The complement of the link retracts to the exterior along the rays of the tubes. -/
theorem exists_retraction (hX : IsLinkExterior L τ E φ) :
    ∃ ρ : C((L.complement : Set SphereThree), E.side),
      ∀ a : (L.complement : Set SphereThree), (a : SphereThree) ∈ E.side →
        (ρ a : SphereThree) = a := by
  classical
  let f : SphereThree → SphereThree := fun x =>
    if h : ∃ i p, τ i p = x ∧ ‖p.2‖ ≤ 1 then
      τ h.choose (h.choose_spec.choose.1,
        h.choose_spec.choose.2 / (‖h.choose_spec.choose.2‖ : ℂ))
    else x
  have hin : ∀ i p, ‖p.2‖ ≤ 1 → f (τ i p) = τ i (p.1, p.2 / (‖p.2‖ : ℂ)) := fun i p hp => by
    have h : ∃ j q, τ j q = τ i p ∧ ‖q.2‖ ≤ 1 := ⟨i, p, rfl, hp⟩
    obtain ⟨h1, h2⟩ := hX.tube_eq_iff.1 h.choose_spec.choose_spec.1
    show dite _ _ _ = _
    rw [dif_pos h, h2, h1]
  have hside : ∀ x ∈ E.side, f x = x := fun x hx => by
    by_cases h : ∃ i p, τ i p = x ∧ ‖p.2‖ ≤ 1
    · obtain ⟨i, p, rfl, hp⟩ := h
      have h1 : ‖p.2‖ = 1 := hp.antisymm (not_lt.1 fun hlt => hX.side_eq.subset hx
        (mem_iUnion.2 ⟨i, p, ⟨trivial, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
      rw [hin i p hp, h1]
      simp
    · exact dif_neg h
  have hmem : ∀ x ∈ (L.complement : Set SphereThree), f x ∈ E.side := fun x hx => by
    rw [hX.side_eq, mem_compl_iff, mem_iUnion]
    rintro ⟨j, q, ⟨-, hq⟩, he⟩
    rw [mem_ball_zero_iff] at hq
    by_cases h : ∃ i p, τ i p = x ∧ ‖p.2‖ ≤ 1
    · obtain ⟨i, p, rfl, hp⟩ := h
      rw [hin i p hp] at he
      obtain ⟨-, rfl⟩ := hX.tube_eq_iff.1 he
      have h0 : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 (hX.snd_ne_zero hx)
      rw [norm_div, Complex.norm_real, norm_norm, div_self h0] at hq
      exact lt_irrefl _ hq
    · rw [show f x = x from dif_neg h] at he
      exact h ⟨j, q, he, hq.le⟩
  -- continuity on the closed cover by the exterior and the closed tubes
  have hK : IsCompact (univ ×ˢ closedBall (0 : ℂ) 1 : Set (Circle × ℂ)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  let T : Option (Fin n) → Set (L.complement : Set SphereThree) := fun o =>
    Subtype.val ⁻¹' o.elim E.side fun i => τ i '' (univ ×ˢ closedBall 0 1)
  have hcont : Continuous fun a : (L.complement : Set SphereThree) => f a := by
    refine (locallyFinite_of_finite T).continuous (eq_univ_of_forall fun a => ?_) (fun o => ?_)
      fun o => ?_
    · refine mem_iUnion.2 ?_
      by_cases ha : (a : SphereThree) ∈ E.side
      · exact ⟨none, ha⟩
      · rw [hX.side_eq, mem_compl_iff, not_not, mem_iUnion] at ha
        obtain ⟨i, hi⟩ := ha
        exact ⟨some i, image_mono (prod_mono subset_rfl ball_subset_closedBall) hi⟩
    · cases o with
      | none => exact E.isCompact_side.isClosed.preimage continuous_subtype_val
      | some i =>
        exact (hK.image (hX.isOpenEmbedding i).continuous).isClosed.preimage
          continuous_subtype_val
    · cases o with
      | none => exact continuous_subtype_val.continuousOn.congr fun a ha => hside a ha
      | some i =>
        choose! p hp using fun a : (L.complement : Set SphereThree) =>
          fun ha : a ∈ T (some i) => (ha : (a : SphereThree) ∈ τ i '' (univ ×ˢ closedBall 0 1))
        have hpc : ContinuousOn p (T (some i)) :=
          (hX.isOpenEmbedding i).isInducing.continuousOn_iff.2
            (continuous_subtype_val.continuousOn.congr fun a ha => (hp a ha).2)
        refine ((hX.isOpenEmbedding i).continuous.comp_continuousOn (hpc.fst.prodMk (hpc.snd.div
          (Complex.continuous_ofReal.comp_continuousOn hpc.snd.norm) fun a ha => ?_))).congr
          fun a ha => ?_
        · have h0 : (p a).2 ≠ 0 :=
            hX.snd_ne_zero (show τ i (p a) ∈ (L.complement : Set SphereThree) by
              rw [(hp a ha).2]; exact a.2)
          simpa using h0
        · rw [← (hp a ha).2]
          exact hin i (p a) (mem_closedBall_zero_iff.1 (hp a ha).1.2)
  exact ⟨⟨fun a => ⟨f a, hmem a a.2⟩, hcont.subtype_mk _⟩, fun a ha => hside a ha⟩

/-- **Discs retreat from the complement into the children of the exterior** of a link of several
components, when these are taut with sutures. -/
theorem discsRetreat (hX : IsLinkExterior L τ E φ) (hn : 2 ≤ n)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree))
    (hc : ∀ Q, E.IsChild φ Q → Q.IsTaut) (hcs : ∀ Q, E.IsChild φ Q → Q.sutures.Nonempty)
    {Q : Piece SphereThree} (hQ : E.IsChild φ Q) :
    Chartwise.DiscsRetreat (L.complement : Set SphereThree) Q.side := by
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨ρ, hρ⟩ := hX.exists_retraction
  refine (Chartwise.DiscsRetreat.of_retraction ρ hρ).trans (Piece.IsChild.discsRetreat hX.isSheet
    (injective_fundamentalGroup_sheet_of_not_disc hN hX.isSheet (fun g hg hgs hgi hgr => ?_) hc hcs)
    hQ) fun x hx => ?_
  · have hm : MapsTo g (sphere 0 1) (E.rPlus \ E.sutures) := fun v hv =>
      ⟨hX.rPlus_eq.ge (hgr (mem_image_of_mem g hv)).1.1,
        fun h => (hgr (mem_image_of_mem g hv)).2 h.2⟩
    rcases (hX.isTaut hW).exists_disc_rPlus hN hg hgi hgs hm with
      ⟨D, hD, hDm, hDr⟩ | ⟨-, hconn, -⟩
    · exact hX.not_hasTrivialCircle (fun _ _ => rfl)
        ⟨D, hD.continuousOn, hD.injOn, .inl fun v hv => (hDm hv).1,
          hDr.trans_subset fun x hx => (hgr hx).1⟩
    · -- the edge has a torus for every component
      have hmem : ∀ i, τ i (1, 1) ∈ τ i '' (univ ×ˢ sphere 0 1) := fun i =>
        ⟨(1, 1), ⟨trivial, by simp⟩, rfl⟩
      have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      have h1 := hconn.isPreconnected.subset_connectedComponentIn
        (hX.torus_subset_edge _ (hmem ⟨0, by omega⟩)) subset_rfl
        (hX.torus_subset_edge _ (hmem ⟨1, by omega⟩))
      rw [hX.connectedComponentIn_edge (hmem _)] at h1
      obtain ⟨p, -, hp⟩ := h1
      exact hij (hX.tube_eq_iff.1 hp).1
  · obtain ⟨ε, hε⟩ := hQ
    exact show (0 : ℝ) ≤ E.height x from le_of_lt (hε.side_subset hx).1

end FloerLinks.Detection.IsLinkExterior

end

/-
Germs along the edge of a piece that is moved to another one.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.CoverTransfer
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.GermsOfLoop
import Canon.Sutured.Floer.Proofs.Product.GermParts
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Germs of a moved piece

Whether the small germs along the edge are onto depends only on the side and on the two parts of the
edge, and it is kept by a homeomorphism between neighbourhoods of two sides that respects them.  A
piece without filled sutures is moved in this way to each of its fillings.

## Main results

* `FurtherTheorems.ZeroSurgery.isGermOnto_of_openPartialHomeomorph`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_filled_eq_empty`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : Piece N} {Q : Piece M} {E : OpenPartialHomeomorph N M}

/-- The small germs along one connected part of the edge are onto if those along its image are. -/
private theorem eventually_isGroupoidOnto_sideGerm (hPE : P.side ⊆ E.source)
    (hside : E '' P.side = Q.side) (hedge : ∀ x ∈ P.side, E x ∈ Q.edge ↔ x ∈ P.edge)
    (hs : ∀ x ∈ P.edge, 0 < P.sign x → 0 < Q.sign (E x)) (hc : IsConnected P.rMinus)
    (hG : IsGermOnto Q.height Q.sign) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  have hpos : ∀ x, 0 ≤ P.height x → (0 < Q.height (E x) ↔ 0 < P.height x) := fun x hx => by
    have h : 0 ≤ Q.height (E x) := hside.le (mem_image_of_mem E hx)
    rw [h.lt_iff_ne', hx.lt_iff_ne']
    exact not_congr (hedge x hx)
  have hback : ∀ y, 0 < Q.height y → ∃ x, 0 < P.height x ∧ E x = y ∧ E.symm y = x := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hside.ge (show y ∈ Q.side from hy.le)
    exact ⟨x, (hpos x hx).1 hy, rfl, E.left_inv (hPE hx)⟩
  have hcE : ContinuousOn E P.side := E.continuousOn.mono hPE
  filter_upwards [eventually_isPathConnected_sideGerm P hc, self_mem_nhdsWithin] with η hη hη0
  -- a small germ of the image comes from the germ of width `η`
  have hK : IsCompact (P.side ∩ {x | η ≤ max (P.height x) (P.sign x)}) :=
    P.isCompactSide.isCompact.inter_right
      (isClosed_le continuous_const (P.continuous_height.max P.continuous_sign))
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (a := 0)
    (f := fun x => max (Q.height (E x)) (Q.sign (E x)))
    (((Q.continuous_height.max Q.continuous_sign).comp_continuousOn hcE).mono inter_subset_left)
    (by
      rintro x ⟨hx, hxη⟩
      rcases (show 0 ≤ P.height x from hx).eq_or_lt with h0 | h0
      · rcases le_max_iff.1 (show η ≤ max (P.height x) (P.sign x) from hxη) with h | h
        · exact absurd (hη0.trans_le h) (h0 ▸ lt_irrefl _)
        · exact lt_max_of_lt_right (hs x h0.symm (lt_of_lt_of_le hη0 h))
      · exact lt_max_of_lt_left ((hpos x hx).2 h0))
  obtain ⟨ε, hε, hεδ⟩ := (hG.and (Ioc_mem_nhdsGT hδ)).exists
  have hsub : {x | 0 < P.height x} ∩ E ⁻¹' sideGerm Q.height Q.sign ε ⊆
      sideGerm P.height P.sign η := by
    rintro x ⟨hx : 0 < P.height x, hxε⟩
    by_contra hn
    refine ((max_lt hxε.2.1 hxε.2.2).trans_le hεδ.2).not_ge (hδK x ⟨hx.le, ?_⟩)
    exact not_lt.1 fun hlt => hn ⟨hx, max_lt_iff.1 hlt⟩
  have hB : IsGroupoidOnto ({x | 0 < P.height x} ∩ E ⁻¹' sideGerm Q.height Q.sign ε)
      {x | 0 < P.height x} := by
    refine hε.1.of_inverse (f := E.symm) (g := E) (E.symm.continuousOn.mono fun y hy => ?_)
      (fun y hy => ?_) (hcE.mono fun x (hx : 0 < P.height x) => hx.le)
      (fun x (hx : 0 < P.height x) => (hpos x hx.le).2 hx)
      (fun x (hx : 0 < P.height x) => E.left_inv (hPE hx.le)) inter_subset_left (fun y hy => ?_)
      fun x hx => hx.2
    · obtain ⟨x, hx, rfl, -⟩ := hback y hy
      exact E.map_source (hPE hx.le)
    · obtain ⟨x, hx, -, rfl⟩ := hback y hy
      exact hx
    · obtain ⟨x, hx, rfl, h⟩ := hback y hy.1
      rw [h]
      exact ⟨hx, hy⟩
  obtain ⟨b, hb⟩ := hη.nonempty
  obtain ⟨a, ha, -⟩ := hB.joined b hb.1
  exact hB.of_between hsub (sideGerm_subset _ _ _) fun c hc =>
    ⟨a, ha, _, (hη.joinedIn c hc a (hsub ha)).somePath_mem⟩

/-- The small germs along the edge are onto if a homeomorphism between neighbourhoods of the sides
carries the side and the two parts of its edge to those of a piece whose small germs are onto. -/
theorem isGermOnto_of_openPartialHomeomorph [T2Space M] [SigmaCompactSpace M]
    [IsManifold (𝓡 3) ∞ M] (hPE : P.side ⊆ E.source) (hside : E '' P.side = Q.side)
    (hedge : ∀ x ∈ P.side, E x ∈ Q.edge ↔ x ∈ P.edge)
    (hpos : ∀ x ∈ P.edge, 0 < Q.sign (E x) ↔ 0 < P.sign x)
    (hneg : ∀ x ∈ P.edge, Q.sign (E x) < 0 ↔ P.sign x < 0)
    (hG : IsGermOnto Q.height Q.sign) : IsGermOnto P.height P.sign := by
  have hpart : ∀ {A : Set N} {B : Set M}, A ⊆ P.edge → B ⊆ Q.edge →
      (∀ x ∈ P.edge, E x ∈ B ↔ x ∈ A) → IsGroupoidOnto B Q.side → IsConnected A := by
    intro A B hA hB hAB hc
    have hBA : B = E '' A := by
      refine Subset.antisymm (fun y hy => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := hside.ge (Piece.edge_subset_side (hB hy))
        exact ⟨x, (hAB x ((hedge x hx).1 (hB hy))).1 hy, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact (hAB x (hA hx)).2 hx
    have hAE : A ⊆ E.source := (hA.trans Piece.edge_subset_side).trans hPE
    have h := ((hc.isPathConnected (isPathConnected_side Q)).isConnected).image E.symm
      (E.symm.continuousOn.mono (by
        rw [hBA]
        rintro _ ⟨x, hx, rfl⟩
        exact E.map_source (hAE hx)))
    rwa [hBA, image_image, image_congr fun x hx => E.left_inv (hAE hx), image_id'] at h
  obtain ⟨hm, hp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  refine (eventually_isGroupoidOnto_sideGerm hPE hside hedge (fun x hx => (hpos x hx).2)
    (hpart (fun x hx => hx.1) (fun x hx => hx.1) (fun x hx => ?_) hm) hG).and
    (eventually_isGroupoidOnto_sideGerm (P := P.neg) (Q := Q.neg) hPE hside hedge
      (fun x hx h => neg_pos.2 ((hneg x hx).2 (neg_pos.1 h)))
      (hpart (B := Q.rPlus) (fun x hx => hx.1) (fun x hx => hx.1) (fun x hx => ?_) hp) hG.neg)
  · exact and_congr (hedge x (Piece.edge_subset_side hx))
      (not_lt.symm.trans ((not_congr (hpos x hx)).trans not_lt))
  · exact and_congr (hedge x (Piece.edge_subset_side hx))
      ((not_lt.symm.trans ((not_congr (hneg x hx)).trans not_lt)).trans neg_nonpos.symm)

/-- If no suture is filled, the small germs along the edge of the piece are onto if those of a
filling are. -/
theorem isGermOnto_of_filled_eq_empty [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]
    {ι : N → M} {γ : ℝ → M} (hQ : IsFilling ι γ P Q) (hf : P.filled = ∅)
    (hG : IsGermOnto Q.height Q.sign) : IsGermOnto P.height P.sign := by
  obtain ⟨E, hPE, rfl, -, -⟩ := hQ.exists_partialHomeomorph
  obtain ⟨_, _, _, _, _, _, -, -, -, -, hedge, -⟩ := hQ.exists_handles
  have hedge : ∀ x ∈ P.edge, E x ∈ Q.edge := fun x hx =>
    (hedge x hx fun z hz => by simp [hf] at hz).1
  have hsign := fun x hx => hQ.sign x hx (hedge x hx)
  refine isGermOnto_of_openPartialHomeomorph hPE (hQ.side_eq_of_filled_eq_empty hf).symm
    (fun x hx => ⟨fun h => ?_, hedge x⟩) (fun x hx => (hsign x hx).1.symm) (fun x hx => ?_) hG
  · exact le_antisymm (not_lt.1 fun h0 => (hQ.height_pos_image h0).ne' h) hx
  · obtain ⟨h1, h2⟩ := hsign x hx
    rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, ← h2, eq_comm]

end FurtherTheorems.ZeroSurgery

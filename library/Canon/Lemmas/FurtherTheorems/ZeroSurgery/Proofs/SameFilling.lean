import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.GermsOfLoop
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.OneCap
import Canon.Sutured.Floer.Proofs.Product.GermParts

/-!
# Germs and caps of pieces with the same sets

Whether the small germs along the edge are onto, and how the edge of a filling of one suture
arises, depends only on the side and on the two parts of the edge, not on the suture function.

## Main results

* `FurtherTheorems.ZeroSurgery.isGermOnto_of_hasSameSets`
* `FurtherTheorems.ZeroSurgery.isOneCap_of_hasSameSets`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A germ of one piece contains a smaller germ of another one with the same interior, if its suture
function is positive on the edge only where that of the other one is. -/
theorem exists_sideGerm_subset {Q Q' : Piece M} (hh : ∀ x, 0 < Q'.height x ↔ 0 < Q.height x)
    (hs : ∀ x ∈ Q.edge, 0 < Q'.sign x → 0 < Q.sign x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ≤ δ, sideGerm Q.height Q.sign ε ⊆ sideGerm Q'.height Q'.sign η := by
  have hK : IsCompact (Q.side ∩ {x | η ≤ max (Q'.height x) (Q'.sign x)}) :=
    Q.isCompactSide.isCompact.inter_right
      (isClosed_le continuous_const (Q'.continuous_height.max Q'.continuous_sign))
  have hpos : ∀ x ∈ Q.side ∩ {x | η ≤ max (Q'.height x) (Q'.sign x)},
      0 < max (Q.height x) (Q.sign x) := by
    rintro x ⟨hx, hxη⟩
    rcases (show 0 ≤ Q.height x from hx).eq_or_lt with h0 | h0
    · refine lt_max_of_lt_right (hs x h0.symm ?_)
      exact (lt_max_iff.1 (hη.trans_le hxη)).resolve_left fun h => h0.not_lt ((hh x).1 h)
    · exact lt_max_of_lt_left h0
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (a := 0)
    (Q.continuous_height.max Q.continuous_sign).continuousOn hpos
  refine ⟨δ, hδ, fun ε hε x hx => ⟨(hh x).2 hx.1, max_lt_iff.1 ?_⟩⟩
  by_contra! hle
  exact ((max_lt hx.2.1 hx.2.2).trans_le hε).not_ge (hδK x ⟨hx.1.le, hle⟩)

/-- Whether the small germs are onto depends only on the sets of the piece. -/
theorem isGermOnto_of_hasSameSets [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]
    {Q Q' : Piece M} (h : Q.HasSameSets Q') (hG : IsGermOnto Q.height Q.sign) :
    IsGermOnto Q'.height Q'.sign := by
  have key : ∀ {R R' : Piece M}, (∀ x, 0 < R'.height x ↔ 0 < R.height x) →
      (∀ x ∈ R.edge, 0 < R'.sign x → 0 < R.sign x) → IsConnected R'.rMinus →
      IsGermOnto R.height R.sign →
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IsGroupoidOnto (sideGerm R'.height R'.sign η) {x | 0 < R'.height x} := by
    intro R R' hR hs hc hg
    filter_upwards [eventually_isPathConnected_sideGerm R' hc, self_mem_nhdsWithin] with η hη hη0
    obtain ⟨δ, hδ, hsub⟩ := exists_sideGerm_subset hR hs hη0
    obtain ⟨ε, hε, hεδ⟩ := (hg.and (Ioc_mem_nhdsGT hδ)).exists
    have hsub' := hsub ε hεδ.2
    rw [show {x | 0 < R'.height x} = {x | 0 < R.height x} from Set.ext hR]
    obtain ⟨b, hb⟩ := hη.nonempty
    obtain ⟨a, ha, -⟩ := hε.1.joined b ((hR b).1 hb.1)
    refine hε.1.of_between hsub' (fun x hx => (hR x).1 hx.1) fun c hc => ?_
    exact ⟨a, ha, _, (hη.joinedIn c hc a (hsub' ha)).somePath_mem⟩
  obtain ⟨hm, hp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  have hs := isPathConnected_side Q
  have h₁ := key h.height_pos_iff (fun x hx => (h.sign_pos_iff hx).1)
    (h.rMinus_eq ▸ (hm.isPathConnected hs).isConnected) hG
  have h₂ := key (R := Q.neg) (R' := Q'.neg) h.height_pos_iff
    (fun x hx hx0 => neg_pos.2 ((h.sign_neg_iff hx).1 (neg_pos.1 hx0)))
    (by
      have : Q'.neg.rMinus = Q.rPlus := by
        rw [← h.rPlus_eq]
        ext x
        simp [Piece.rPlus, Piece.rMinus, Piece.neg]
      exact this ▸ (hp.isPathConnected hs).isConnected) hG.neg
  exact h₁.and h₂

/-- How the edge of a filling of one suture arises depends only on the sets of the filling. -/
theorem isOneCap_of_hasSameSets {ι : N → M} {P : Piece N} {Q Q' : Piece M}
    {c : Circle × ℝ → N} {f : Bool → ℂ → M} (h : Q.HasSameSets Q') (hc : IsOneCap ι P Q c f) :
    IsOneCap ι P Q' c f where
  __ := hc
  mapsTo_cap b w hw := by
    obtain ⟨h₁, h₂⟩ := hc.mapsTo_cap b hw
    refine ⟨h.edge_eq ▸ h₁, ?_⟩
    cases b
    · simpa [Piece.sideSign, h.sign_neg_iff h₁] using h₂
    · simpa [Piece.sideSign, h.sign_pos_iff h₁] using h₂
  core y hy := h.edge_eq ▸ hc.core y hy
  cover y hy := hc.cover y (h.edge_eq ▸ hy)

end FurtherTheorems.ZeroSurgery

end

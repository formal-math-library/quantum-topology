/-
A three-manifold with a contact pair is not an L-space.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OneFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.ContactPairFlows
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.NotLSpace
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.ReebSign
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Thin

/-!
# A three-manifold with a contact pair is not an L-space

The Reeb fields of a contact pair are changed to a pair of flows with small discs.  In thin boxes
about the discs they give two flows with the same boxes, on each of which the short orbits have the
least integrals of a one-form.  So the manifold is not an L-space.

## Main results

* `FurtherProofs.TautFoliation.IsContactPair.not_isLSpace`.
-/

open Set
open Canon FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A closed connected three-manifold with a contact pair is not an L-space.** -/
theorem IsContactPair.not_isLSpace (h : IsContactPair o β α α') : ¬ HeegaardFloer.IsLSpace M := by
  intro hM
  obtain ⟨n, e, he, hei, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨k, hk, K, hK, L, hL, τ₀, -, hpair⟩ := h.exists_discPair he hei.injective hed
  let Y : Canon.ClosedOrientedManifold 3 := ⟨M, o.toOther⟩
  obtain ⟨C, hC, hshort⟩ := exists_hasShortActions (M := Y) he hed hk hK hL
  obtain ⟨r, hr, N, P, D, l, l', hN, hl, hl', hD, hPc, hPh, hhits, hhits', hlong, hlong'⟩ :=
    hpair C hC 1 one_pos
  have hh := hPh.trans_le hD.halfHeight_le
  obtain ⟨s, hs, h1⟩ := hshort P.discs hr.1 hr.2.le hh le_rfl (hPc ▸ hD.norm_differential_le)
    hlong hhits true hl (by simpa [side] using hl.forall_extDeriv_pos hD hPc)
  have hneg : (fun x => side false • l' x) = -l' := funext fun x => neg_one_smul ℝ (l' x)
  obtain ⟨s', hs', h1'⟩ := hshort P.partner.toFlowDiscs hr.1 hr.2.le hh le_rfl
    (hPc ▸ hD.norm_differential_le) hlong' hhits' false hl'
    (hneg ▸ hl'.forall_extDeriv_neg_pos (F := P.partner.toFlowDiscs) hD hPc)
  obtain ⟨ε₀, hε₀, htwo⟩ := P.exists_twoFlows (M := Y)
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hε₀ (div_pos (lt_min hs hs') four_pos))
  obtain ⟨hεε₀, hεs⟩ := lt_min_iff.1 hε'
  rw [lt_div_iff₀' four_pos, lt_min_iff] at hεs
  obtain ⟨T, hTd, -, rfl, hTp, -⟩ := htwo ε ⟨hε, hεε₀⟩
  obtain ⟨l₁, g, h2⟩ := h1 T.boxes hTd hεs.1.le T.settles T.settles_reverse T.hasLines.hasLines
    T.hasLines_reverse.hasLines
  obtain ⟨l₁', g', h2'⟩ := h1' (T.boxes.withPartner T.partner) hTp hεs.2.le T.settles_partner
    T.settles_partner_reverse T.hasLinesIn_partner.hasLines T.hasLinesIn_partner_reverse.hasLines
  refine T.not_isLSpace hN ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Nat.finite_of_card_ne_zero hM.1.ne'⟩ (fun i x hx => ?_) h2 h2' hM
  rw [hTd, hPc] at hx ⊢
  exact hD.positive i x hx

end FurtherProofs.TautFoliation

/-
Lemmas only: signed starts of links whose exterior has a step sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPiece
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LinkThickSurface
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.NegativePart

/-!
# Signed starts from step sheets

Let spheres bound balls in the complement of a link.  A step sheet of the exterior of an oriented
tube of the link cuts off a taut first piece, and what that piece leaves out is a thickened surface
with signed parts carrying all loops.  So the link has a signed start with the edge of the cut.

## Main results

* `FloerLinks.Detection.IsLinkExterior.exists_isSignedStart`
-/

noncomputable section

open Set Metric Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **A step sheet gives a signed start**: a taut piece of the complement with sutures in every
component of its edge, into which discs retreat, and whose edge is that of a cut along the sheet. -/
theorem IsLinkExterior.exists_isSignedStart {T : Knot.Tube L} {E : Piece SphereThree}
    {φ : SphereThree → ℂ} (hX : IsLinkExterior L T.circleTube E φ) (hn : 2 ≤ n)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) (hs : E.IsStepSheet φ) :
    ∃ W : Piece SphereThree, W.IsTaut ∧ W.HasEdgeSutures ∧ W.filled = ∅ ∧ W.sutures.Nonempty ∧
      W.side ⊆ (L.complement : Set SphereThree) ∧
      Chartwise.DiscsRetreat (L.complement : Set SphereThree) W.side ∧
      (∃ ε, E.IsAdmissibleWidth φ ε ∧ W.edge = {x | E.cutHeight φ ε x = 0}) ∧
      ∃ N Q σ c₀, Lattice.IsSignedStart L N Q σ c₀ W := by
  obtain ⟨ε, ⟨P, w₀, hadm, -, hheight, hsign, hf, hw1, hw2, hsut, ht, hE, hne, hsub, hr⟩,
      hpart, hε⟩ :=
    ((hX.eventually_exists_firstPiece hn hW hs).and
      ((eventually_all.2 fun b => eventually_part_of_isTubeAngle
        (isTubeAngle_of_isLinkExterior hX) hX.sign_eq hX.isSheet b).and
          (Ioo_mem_nhdsGT (show (0 : ℝ) < 4 by norm_num)))).exists
  obtain ⟨W, hWt, hWh, hWs, hWf, hst⟩ := exists_isSignedStart_of_isLinkExterior
    (zero_lt_two.trans_le hn) T hT hX hadm hε.2 hheight hsign hw1 hw2 hsut ht hE hf hpart
  have hedge : W.edge = P.edge := by unfold Piece.edge; rw [hWh]
  have hside : W.side = P.side := by unfold Piece.side; rw [hWh]
  exact ⟨W, hWt, fun x hx => by rw [hedge] at hx ⊢; rw [hWs]; exact hE x hx, hWf, hWs ▸ hne,
    hside ▸ hsub, hside ▸ hr, ⟨ε, hadm, hedge.trans (by unfold Piece.edge; rw [hheight])⟩, hst⟩

end FloerLinks.Detection

end

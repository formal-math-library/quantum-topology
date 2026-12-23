/-
Lemmas only: the first piece of the hierarchy of a link that is not split.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceCut
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceRetreat
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceSheet
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceSutures

/-!
# The first piece

A link exterior cut along a step sheet which is the angle of the discs near the edge is, for every
small width, one piece: taut, with a suture in every component of its edge and nothing to fill.
Its sutures are one parallel in every tube, at one point of the discs, and discs of the complement
of the link retreat into it.

## Main results

* `FloerLinks.Detection.IsLinkExterior.isTaut_child`
* `FloerLinks.Detection.IsLinkExterior.eventually_exists_firstPiece`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- **The children of a step sheet of a link exterior are taut**, of every width. -/
theorem isTaut_child (hX : IsLinkExterior L τ E φ)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) (hs : E.IsStepSheet φ)
    {Q : Piece SphereThree} (hQ : E.IsChild φ Q) : Q.IsTaut := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ε, hQ⟩ := hQ
  exact hs.isTaut_of_sphereFree (ManifoldOrientation.sphere 3) (hX.isTaut hW) hQ
    fun Q' hQ' => (hX.hasEdgeSutures hs.1 hQ').sphereFree

/-- The children of a sheet of the exterior of a link, every component of which meets the edge,
have sutures. -/
theorem sutures_nonempty_child (hX : IsLinkExterior L τ E φ) (hn : 0 < n) (hm : E.MeetsEdge φ)
    {Q : Piece SphereThree} (hQ : E.IsChild φ Q) : Q.sutures.Nonempty := by
  obtain ⟨ε, hQ⟩ := hQ
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨x, hx⟩ : Q.edge.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have hclop : IsClopen Q.side := by
      refine ⟨isClosed_le continuous_const Q.continuous_height, ?_⟩
      rw [show Q.side = {x | 0 < Q.height x} from Set.ext fun x => ⟨fun (h : 0 ≤ Q.height x) =>
        h.lt_of_ne fun h' => (eq_empty_iff_forall_notMem.1 h0) x h'.symm,
        fun (h : 0 < Q.height x) => h.le⟩]
      exact isOpen_lt continuous_const Q.continuous_height
    have hu := hclop.eq_univ Q.isConnected.nonempty
    have he := hX.torus_subset_edge ⟨0, hn⟩ ⟨(1, 1), ⟨trivial, by simp⟩, rfl⟩
    exact (hQ.side_subset (hu.ge (mem_univ _))).1.ne' he
  obtain ⟨y, -, hy⟩ := hX.hasEdgeSutures hm hQ x hx
  exact ⟨y, hy⟩

/-- **The first piece of a link whose complement has only standard spheres**: for each small
width the cut of the exterior along a step sheet, near the edge the angle of the discs, is one
taut child with a suture in every component of its edge, nothing filled and one parallel in every
tube as sutures, into which discs retreat from the complement of the link. -/
theorem eventually_exists_firstPiece (hX : IsLinkExterior L τ E φ) (hn : 2 ≤ n)
    (hW : Chartwise.SpheresBoundBalls (L.complement : Set SphereThree)) (hs : E.IsStepSheet φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (P₀ : Piece SphereThree) (w₀ : ℂ),
      E.IsAdmissibleWidth φ ε ∧ E.IsChildOfWidth φ ε P₀ ∧ P₀.height = E.cutHeight φ ε ∧
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) ∧
      P₀.filled = ∅ ∧ 1 < ‖w₀‖ ∧ ‖w₀‖ < 2 ∧
      P₀.sutures = ⋃ i, range (fun z : Circle => τ i (z, w₀)) ∧
      P₀.IsTaut ∧ P₀.HasEdgeSutures ∧ P₀.sutures.Nonempty ∧
      P₀.side ⊆ (L.complement : Set SphereThree) ∧
      Chartwise.DiscsRetreat (L.complement : Set SphereThree) P₀.side := by
  have hφ := hX.isSheet
  have hm : E.MeetsEdge φ := hs.1
  filter_upwards [hφ.eventually_isConnected_cut
      (hX.isConnected_interior_sdiff_sheet (by omega) hm),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 4 / 17 by norm_num)] with ε hcon hε
  obtain ⟨hadm, hcon⟩ := hcon
  obtain ⟨x₀, hx₀⟩ := hcon.nonempty
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hadm hx₀
  have hQside : Q.side = {x | 0 ≤ E.cutHeight φ ε x} := by
    rw [hQs]
    exact (connectedComponentIn_subset _ _).antisymm
      (hcon.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl)
  have hQedge : Q.edge = {x | E.cutHeight φ ε x = 0} := by
    rw [hQ.edge_eq, hQside]
    exact inter_eq_right.2 fun x (hx : E.cutHeight φ ε x = 0) => hx.ge
  obtain ⟨U, hU, hQU, he⟩ := hQ.2.2.1
  let P₀ : Piece SphereThree := {
    height := E.cutHeight φ ε
    sign := Q.sign
    filled := ∅
    isCompactSide := (hadm.2 ε ⟨hadm.1, le_rfl⟩).1
    contMDiff_sign := Q.contMDiff_sign
    transverse := fun y hy hys => by
      have hyQ : y ∈ Q.edge := hQedge.ge hy
      have hev : (fun z => (E.cutHeight φ ε z, Q.sign z)) =ᶠ[𝓝 y]
          fun z => (Q.height z, Q.sign z) := by
        filter_upwards [hU.mem_nhds (hQU (show 0 ≤ Q.height y from hyQ.ge))] with z hz
        rw [he hz]
      rw [hev.mfderiv_eq]
      exact Q.transverse y hyQ hys
    isConnected := hcon
    filled_subset := empty_subset _
    filled_components := fun _ hx => absurd hx (notMem_empty _) }
  have hedge : P₀.edge = {x | E.cutHeight φ ε x = 0} := rfl
  have hiff : ∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
      (P₀.sign x = 0 ↔ E.cutSign φ x = 0) := fun x hx => hQ.2.2.2.1 x (hQedge.ge hx)
  have hP : E.IsChildOfWidth φ ε P₀ :=
    ⟨hadm, ⟨x₀, hx₀, (hcon.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl).antisymm
      (connectedComponentIn_subset _ _)⟩, ⟨univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩,
      hiff, fun x _ => iff_of_false (notMem_empty x) fun ⟨y, _, hy⟩ => hy.elim
        (fun h => by simp [hX.filled_eq] at h)
        fun ⟨_, c, _, _, _, _, hc, _⟩ => by simpa [hX.filled_eq] using hc 1⟩
  have hchild : ∀ Q', E.IsChild φ Q' → Q'.IsTaut := fun Q' hQ' => hX.isTaut_child hW hs hQ'
  obtain ⟨t₀, h₀, h₀', huniq⟩ := exists_cutSuture hε.1 hε.2
  obtain ⟨hh, -, -⟩ := hX.cut_arcPoint hε.1 ⟨0, by omega⟩ 1 (t := t₀) (by linarith)
  refine ⟨P₀, arcPoint ε t₀, hadm, hP, rfl, hiff, rfl, ?_, ?_, ?_, hchild _ ⟨ε, hP⟩,
    hX.hasEdgeSutures hm hP, hX.sutures_nonempty_child (by omega) hm ⟨ε, hP⟩,
    fun x hx => hX.side_subset_complement (le_of_lt (show 0 < E.height x from
      (hP.side_subset hx).1)),
    hX.discsRetreat hn hW hchild (fun _ h => hX.sutures_nonempty_child (by omega) hm h)
      ⟨ε, hP⟩⟩
  · rw [norm_arcPoint]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [hε.1, sq_nonneg t₀])
  · rw [norm_arcPoint, Real.sqrt_lt' two_pos]
    linarith
  · rw [hP.sutures_eq, hedge, ← hX.cutSutures_eq hε.1 h₀ h₀' hε.2 huniq]
    rfl

end FloerLinks.Detection.IsLinkExterior

end

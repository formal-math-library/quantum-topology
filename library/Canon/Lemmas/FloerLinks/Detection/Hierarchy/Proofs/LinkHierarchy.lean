/-
The hierarchy of a taut piece in an open part of the three-sphere, with several edge components.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.ChainlessEdge
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.Opens

/-!
# The hierarchy of a piece in a link complement

A taut piece in a connected open part `W` of the three-sphere, with sutures on every component of
its edge, is cut along sheets with reaching rims into balls with one suture when spheres in `W`
bound balls and discs of `W` retreat into it: inside `W` chains of stages get shorter along good
sheets, and where none is left the edge is connected, so the hierarchy of the sphere takes over.

## Main results

* `FloerLinks.Detection.property_of_linkHierarchy`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- A property of pieces of the three-sphere that holds of the taut balls with one suture and
passes back from the children of a sheet with reaching rim holds of a taut piece with sutures on
every component of its edge and none to fill, in a connected open part of the sphere in which
spheres bound balls and from which discs retreat into the piece. -/
theorem property_of_linkHierarchy {W : Set SphereThree} (hW : IsOpen W) (hWc : IsConnected W)
    (hB : Chartwise.SpheresBoundBalls W) {P₀ : Piece SphereThree} (h₀ : P₀.IsTaut)
    (hE₀ : P₀.HasEdgeSutures) (hf₀ : P₀.filled = ∅) (hne : P₀.edge.Nonempty) (hsub : P₀.side ⊆ W)
    (hr : Chartwise.DiscsRetreat W P₀.side) {C : Piece SphereThree → Prop}
    (hcut : ∀ (P : Piece SphereThree) φ ε, P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
      P.IsSheet φ → P.MeetsEdge φ → P.HasReachingRim φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → P'.IsTaut ∧ P'.HasEdgeSutures ∧ C P') → C P)
    (hball : ∀ P : Piece SphereThree, P.IsTaut →
      Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsConnected P.sutures → C P) :
    C P₀ := by
  let U : Opens SphereThree := ⟨W, hW⟩
  have : Nonempty U := Nonempty.intro ⟨hWc.nonempty.some, hWc.nonempty.some_mem⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hWc
  have : SecondCountableTopology SphereThree :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : LocallyCompactSpace SphereThree :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : LocallyCompactSpace U := hW.locallyCompactSpace
  have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hcopy : IsOpensCopy (restrictOpens (W := U) P₀ hsub) P₀ :=
    isOpensCopy_restrictOpens hsub hf₀
  have hne' : (restrictOpens (W := U) P₀ hsub).side ≠ univ := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hz, -⟩ := hcopy.edge_eq.le hx
    exact Chartwise.IsCompactSide.ne_univ_of_zero
      (restrictOpens (W := U) P₀ hsub).isCompactSide hz
  refine Piece.IsTaut.induction_hierarchy ((ManifoldOrientation.sphere 3).restrict U)
    (spheresBoundBalls_univ_opens (W := U) hB) (C := fun P => ∀ Q, IsOpensCopy P Q → C Q) (fun P hP hE hf hne hr hno Q hQ => ?_)
    (fun P φ hP hE hf hgood _ _ hreach hchild Q hQ => ?_) (hcopy.isTaut_left h₀)
    (hcopy.hasEdgeSutures_left hE₀) hcopy.filled_left hne'
    (discsRetreat_preimage_opens (W := U) hr hsub) P₀ hcopy
  · -- without stages the edge is connected and the hierarchy of the sphere takes over
    have hPc : IsConnected P.edge :=
      isConnected_edge_of_not_hasChain hP.spheresBoundBalls hr hne hno
    have hQc : IsConnected Q.edge :=
      hQ.edge_eq ▸ hPc.image _ continuous_subtype_val.continuousOn
    obtain ⟨x, hx⟩ := hQc.nonempty
    refine property_of_hierarchy (hQ.isTaut hP) hQc
      ((hQ.hasEdgeSutures hE x hx).mono inter_subset_right) hQ.filled_right
      (fun P' φ ε hS ht hg hr' hε hc => ?_) fun P' _ ht he hconn => hball P' ht he hconn
    have hs₀ := (hQ.hasEdgeSutures hE x hx).mono inter_subset_right
    have hes : ∀ P'' : Piece SphereThree, IsStage Q P'' → P''.HasEdgeSutures := fun P'' h z hz => by
      obtain ⟨w, hw⟩ := h.sutures_nonempty hs₀
      exact ⟨w, (h.isConnected_edge hQc).isPreconnected.subset_connectedComponentIn hz subset_rfl
        hw.1, hw⟩
    have hcutting := hg.isCutting ht (hS.isConnected_edge hQc) (hS.sutures_nonempty hs₀)
    refine hcut P' φ ε ht (hes P' hS) (hS.filled_eq_empty hQ.filled_right) hg.1 hg.2.1 hr' hε
      fun P'' hP'' => ⟨hcutting.2.2.2.1 P'' ⟨ε, hP''⟩, hes P'' (hS.child hg.1 hg.2.1 hg.2.2.1
        hg.2.2.2.1 hcutting.2.2.2.1 hcutting.2.2.2.2.1 ⟨ε, hP''⟩), hc P'' hP''⟩
  · -- a sheet, its width and the children pass to the copy
    obtain ⟨φ', hφ', hev⟩ := hQ.exists_sheet hgood.1
    obtain ⟨ε₁, -, hε₁⟩ := hφ'.exists_isAdmissibleWidth one_pos
    obtain ⟨ε, hεle, hε⟩ := hgood.1.exists_isAdmissibleWidth hε₁.1
    refine hcut Q φ' ε (hQ.isTaut hP) (hQ.hasEdgeSutures hE) hQ.filled_right hφ'
      (hQ.meetsEdge hev hgood.2.1) (hQ.hasReachingRim hev hreach) (hε₁.mono ⟨hε.1, hεle⟩)
      fun Q' hQ' => ?_
    obtain ⟨P', hP', hcopy'⟩ := hQ.exists_child hev hε hQ'
    obtain ⟨ht', hE', hC'⟩ := hchild P' ⟨ε, hP'⟩
    exact ⟨hcopy'.isTaut ht', hcopy'.hasEdgeSutures hE', hC' Q' hcopy'⟩

end FloerLinks.Detection

end

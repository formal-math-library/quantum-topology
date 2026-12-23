/-
Connected sums of oriented link diagrams.
-/
import Canon.Lemmas.Diagram.ConnectSumCircles
import Canon.Lemmas.Diagram.ConnectedSum
import Canon.Lemmas.LinkPoly.CableIso
import Canon.Lemmas.LinkPoly.Mutation.Parallel.GlueMap
import Canon.Published2.OrientedDiagram.ConnectedSum

/-!
# Connected sums of oriented link diagrams

In the proofs an oriented link diagram is a connected sum of two others when its darts are those of
the two diagrams and its edges are theirs, except for one edge of each that is cut and joined to the
other.  This holds exactly when the diagram is the official connected sum, up to the names of its
crossings.

## Main results

* `Published2.Links.Diagram.exists_isConnectedSum_iff`: the two notions agree.
* `Published2.Links.Diagram.isConnectedSum_edge_iff`: the two ends of the cut edges play the same
  role, so the two strands may be taken to leave their crossings there.
-/

open _root_.Diagram _root_.Diagram.PD Sum

namespace Published2.Links.Diagram

variable {D K D' : PD} {o : D.Orientation} {oK : K.Orientation} {o' : D'.Orientation} {a : D.Dart}
  {b : K.Dart}

/-- In a connected sum the strands run the same way at the two darts where the edges are cut. -/
theorem out_eq_of_isConnectedSum {ψ : D.Dart ⊕ K.Dart ≃ D'.Dart}
    (h : IsConnectedSum D K D' o oK o' a b ψ) : o.out a = oK.out b := by
  have h1 := h.out (inl a)
  have h2 := h.out (inr (K.edge b))
  rw [← h.edge_left, o'.out_edge, h1] at h2
  simpa [oK.out_edge] using h2

/-- The two edges of a connected sum may be given by their other ends. -/
theorem isConnectedSum_edge_iff {ψ : D.Dart ⊕ K.Dart ≃ D'.Dart} :
    IsConnectedSum D K D' o oK o' (D.edge a) (K.edge b) ψ ↔
      IsConnectedSum D K D' o oK o' a b ψ := by
  have key : ∀ {a b}, IsConnectedSum D K D' o oK o' a b ψ →
      IsConnectedSum D K D' o oK o' (D.edge a) (K.edge b) ψ := fun h =>
    { h with
      edge_inl := fun d h1 h2 => h.edge_inl d (by rwa [D.edge_edge] at h2) h1
      edge_inr := fun d h1 h2 => h.edge_inr d (by rwa [K.edge_edge] at h2) h1
      edge_left := by rw [K.edge_edge]; exact h.edge_right
      edge_right := by rw [D.edge_edge]; exact h.edge_left }
  refine ⟨fun h => ?_, key⟩
  have := key h
  rwa [D.edge_edge, K.edge_edge] at this

/-- The edges of a connected sum are those of the official one. -/
theorem edge_eq_of_isConnectedSum {ψ : D.Dart ⊕ K.Dart ≃ D'.Dart}
    (h : IsConnectedSum D K D' o oK o' a b ψ) (u : D.Dart ⊕ K.Dart) :
    D'.edge (ψ u) = ψ (connectSumEdge a b u) := by
  have key : ∀ {x y}, D'.edge x = y → D'.edge y = x := fun e => e ▸ D'.edge_edge _
  rcases u with d | d <;> unfold connectSumEdge <;> dsimp only <;> split_ifs with h1 h2
  · exact h1 ▸ h.edge_left
  · exact h2 ▸ h.edge_right
  · exact h.edge_inl d h1 h2
  · exact h1 ▸ key h.edge_right
  · exact h2 ▸ key h.edge_left
  · exact h.edge_inr d h1 h2

/-- **Connected sums.**  Let `X`, `Y` and `Z` be oriented link diagrams, and let strands leave
crossings of `X` and `Y` at the darts `a` and `b`.  Then `Z` is a connected sum of `X` and `Y` along
the edges at `a` and `b` in the sense of the proofs exactly when it is the official connected sum,
up to the names of the crossings and of the darts around them. -/
theorem exists_isConnectedSum_iff (X Y Z : Σ D : PD, D.Orientation)
    (a : {a : X.1.Dart // X.2.out a = true}) (b : {b : Y.1.Dart // Y.2.out b = true}) :
    (∃ ψ, IsConnectedSum X.1 Y.1 Z.1 X.2 Y.2 Z.2 a b ψ) ↔
      IsoCarrying (OrientedDiagram.connectedSum X Y a b).1 Z.1
        (OrientedDiagram.connectedSum X Y a b).2.out Z.2.out := by
  obtain ⟨D, o⟩ := X
  obtain ⟨K, oK⟩ := Y
  obtain ⟨D', o'⟩ := Z
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have ho : ∀ u, (D.connectSum a K b).isOver (sumDart D K u) = Sum.elim D.isOver K.isOver u := by
    rintro (d | d)
    exacts [connectSum_isOver_sumInl d, connectSum_isOver_sumInr d]
  have hout : ∀ u, (OrientedDiagram.connectedSum ⟨D, o⟩ ⟨K, oK⟩ ⟨a, ha⟩ ⟨b, hb⟩).2.out
      (sumDart D K u) = Sum.elim o.out oK.out u := fun u =>
    congrArg (Sum.elim o.out oK.out) ((sumDart D K).symm_apply_apply u)
  constructor
  · rintro ⟨ψ, h⟩
    have hψ : ∀ u, ((sumDart D K).symm.trans ψ) (sumDart D K u) = ψ u := fun u =>
      congrArg ψ ((sumDart D K).symm_apply_apply u)
    have hrot : ∀ u, D'.rot (ψ u) = ψ (Sum.map D.rot K.rot u) := by
      intro u
      have hsm : ∀ f, D'.smooth (fun _ => f) (ψ u) =
          ψ (Sum.map (D.smooth fun _ => f) (K.smooth fun _ => f) u) := fun f =>
        f.rec (h.smooth_false u) (h.smooth_true u)
      rw [rot_eq_smooth, h.isOver, hsm]
      rcases u with d | d
      · exact congrArg (fun x => ψ (inl x)) (D.rot_eq_smooth d).symm
      · exact congrArg (fun x => ψ (inr x)) (K.rot_eq_smooth d).symm
    refine isoCarrying_of_dartEquiv ((sumDart D K).symm.trans ψ) h.loops.symm
      (fun x => ?_) (fun x => ?_) (fun x => ?_) fun x => ?_ <;>
      obtain ⟨u, rfl⟩ := (sumDart D K).surjective x
    · have h1 : (D.connectSum a K b).rot (sumDart D K u) = sumDart D K (Sum.map D.rot K.rot u) := by
        rcases u with u | u <;> rfl
      exact (congrArg _ h1).trans ((hψ _).trans ((hrot u).symm.trans
        (congrArg D'.rot (hψ u)).symm))
    · exact (congrArg _ (connectSum_edge_sumDart u)).trans ((hψ _).trans
        ((edge_eq_of_isConnectedSum h u).symm.trans (congrArg D'.edge (hψ u)).symm))
    · exact (congrArg D'.isOver (hψ u)).trans ((h.isOver u).trans (ho u).symm)
    · exact (congrArg o'.out (hψ u)).trans ((h.out u).trans (hout u).symm)
  · intro h
    obtain ⟨e, r, hvia, hdir⟩ := h.exists_isIsoVia
    have he : ∀ u v, connectSumEdge a b u = v →
        D'.edge (hvia.dartEquiv (sumDart D K u)) = hvia.dartEquiv (sumDart D K v) := fun u v huv =>
      (hvia.edge_dartEquiv _).trans
        (congrArg hvia.dartEquiv ((connectSum_edge_sumDart u).trans (congrArg _ huv)))
    have hs : ∀ f u, D'.smooth (fun _ => f) (hvia.dartEquiv (sumDart D K u)) =
        hvia.dartEquiv (sumDart D K (Sum.map (D.smooth fun _ => f) (K.smooth fun _ => f) u)) := by
      intro f u
      refine (hvia.smooth_dartEquiv (fun _ => f) _).trans (congrArg hvia.dartEquiv ?_)
      rcases u with d | d
      exacts [connectSum_smooth_sumInl (fun _ => f) d, connectSum_smooth_sumInr (fun _ => f) d]
    exact ⟨(sumDart D K).trans hvia.dartEquiv,
      { loops := hvia.loops_eq.symm
        smooth_false := hs false
        smooth_true := hs true
        isOver := fun u => (hvia.isOver_dartEquiv _).trans (ho u)
        out := fun u => (congrFun hdir _).trans ((hvia.mapOrientation_out _ _).trans (hout u))
        edge_inl := fun d h1 h2 => he _ _ ((if_neg h1).trans (if_neg h2))
        edge_inr := fun d h1 h2 => he _ _ ((if_neg h1).trans (if_neg h2))
        edge_left := he _ _ (if_pos rfl)
        edge_right := he _ _ ((if_neg (D.edge_ne a)).trans (if_pos rfl)) }⟩

end Published2.Links.Diagram

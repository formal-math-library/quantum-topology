import Canon.Lemmas.KhovanovRozansky.VertexBridge

/-!
# The graph at a vertex of the cube is a resolution of the diagram

The graph that replaces the crossings of an oriented link diagram at a vertex `s` of its cube of
resolutions is the resolution of the diagram with wide edges at the positive crossings where `s`
vanishes and at the negative crossings where it does not.  The marks of the graph are named by
the arcs through the crossings, so the components without crossings are its loops without marks;
in the resolution each of them carries a mark.
-/

namespace Published3.Links.VertexResolution

open KhovanovRozansky KhovanovRozansky.complex

variable (D : Diagram.PD) (o : D.Orientation)

/-- A crossing is positive for Khovanov and Rozansky exactly when its usual sign is `-1`. -/
theorem isPositive_iff_sign (c : D.Crossing) :
    isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true ↔ D.sign o c = -1 := by
  rw [isPositive_iff_sign_mirror, D.mirror_sign o ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ rfl c,
    neg_eq_iff_eq_neg]

/-- The marks next to a crossing, named by the arcs on which they lie. -/
theorem markEdge_comp_vertexMarks (c : D.Crossing) :
    (markEdge D o ∘ vertexMarks D o c : Fin 4 → D.Edge) = resolutionMarks D o c := by
  obtain ⟨h0, h1, h2, h3⟩ := markEdge_vertexMarks D o c
  funext k
  fin_cases k
  exacts [h0, h1, h2, h3]

/-- Let the crossings chosen by `W` be those where the coordinate of the vertex `s` is `1` and the
sign is `-1`, or the coordinate is `0` and the sign is `1`.  The resolution chosen by `W` has the
wide edges and the arcs of the graph at the vertex `s`, each mark being replaced by the arc of the
diagram on which it lies, and besides them only the components of the diagram without crossings,
each with a mark.  In the graph at the vertex these are the loops without marks.  Different marks
lie on different arcs. -/
theorem resolution_eq_vertexClosedGraph (s W : Fin D.numCrossings → Bool)
    (hW : ∀ c, W c = true ↔ (s c = true ↔ D.sign o c = -1)) :
    (resolution D o W).wide
        = (vertexClosedGraph D o s).wide.map (fun t => markEdge D o ∘ t) ∧
      (resolution D o W).arcs
        = ((vertexClosedGraph D o s).arcs.map (Prod.map (markEdge D o) (markEdge D o)) :
            List (D.Edge × D.Edge)) ++
          (List.finRange D.loops).map (fun l => (loopArc D l, loopArc D l)) ∧
      (resolution D o W).loops = 0 ∧ (vertexClosedGraph D o s).loops = D.loops ∧
      Function.Injective (markEdge D o) := by
  have hW' : (fun c => isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c)
      = W := by
    funext c
    rw [Bool.eq_iff_iff, hW, ← isPositive_iff_sign, beq_iff_eq, Bool.eq_iff_iff]
    exact Iff.comm
  refine ⟨?_, ?_, rfl, rfl, markEdge_injective D o⟩
  · show resolutionWide D o W = (vertexWide (vertexMarks D o) _).map _
    rw [hW']
    exact (List.map_congr_left fun c _ => (markEdge_comp_vertexMarks D o c).symm).trans
      (List.map_map (f := vertexMarks D o) (g := fun t => markEdge D o ∘ t)).symm
  · show resolutionArcs D o W = (vertexArcs (vertexMarks D o) _).map _ ++ _
    rw [hW']
    refine congrArg (· ++ _) (Eq.trans (List.flatMap_congr fun c _ => ?_) List.map_flatMap.symm)
    have h := fun k => congrFun (markEdge_comp_vertexMarks D o c) k
    show [(resolutionMarks D o c 0, resolutionMarks D o c 3),
        (resolutionMarks D o c 1, resolutionMarks D o c 2)] = _
    rw [← h 0, ← h 1, ← h 2, ← h 3]
    rfl

end Published3.Links.VertexResolution

/-
The triple diagram of three families of circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple

/-!
# The triple diagram of three families

Three families of circles on the surface of a pointed diagram form a triple diagram, called
`FarFloer.Signs.moveTriple` in the proofs.  Officially a triple diagram is a
`FloerAnalysis.MultiDiagram` with three families.

## Main result

* `Published2.Links.MultiDiagram.exists_moveTriple_eq`: every official triple diagram is the triple
  of its three families on the surface of the diagram of two of them.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy

namespace Published2.Links.MultiDiagram

/-- **The triple diagrams agree.**  Let `T` be an official multi-diagram with three families.  They
satisfy the conditions of the proofs on the surface of the pointed diagram of the families `0` and
`1`, and `T` is their triple there.  So the triples of the proofs are the official ones. -/
theorem exists_moveTriple_eq (T : FloerAnalysis.MultiDiagram 3) :
    ∃ (ha : IsDiagramFamily (T.pair 0 1 (by decide)) (T.curve 0))
      (hb : IsDiagramFamily (T.pair 0 1 (by decide)) (T.curve 1))
      (hc : IsDiagramFamily (T.pair 0 1 (by decide)) (T.curve 2))
      (hab : CurveFamily.Crosses (T.curve 0) (T.curve 1))
      (hbc : CurveFamily.Crosses (T.curve 1) (T.curve 2))
      (hac : CurveFamily.Crosses (T.curve 0) (T.curve 2))
      (h : circleSet (T.curve 0) ∩ circleSet (T.curve 1) ∩ circleSet (T.curve 2) = ∅),
      FarFloer.Signs.moveTriple ha hb hc hab hbc hac h = T := by
  have hf (i : Fin 3) : IsDiagramFamily (T.pair 0 1 (by decide)) (T.curve i) :=
    ⟨T.curve_isSmoothEmbedding i, T.curve_disjoint i, fun m => T.w_notMem m i, T.component i⟩
  refine ⟨hf 0, hf 1, hf 2, T.transverse 0 1 (by decide), T.transverse 1 2 (by decide),
    T.transverse 0 2 (by decide), ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun x ⟨⟨h₀, h₁⟩, h₂⟩ => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 h₀
    obtain ⟨j, hj⟩ := mem_iUnion.1 h₁
    obtain ⟨l, hl⟩ := mem_iUnion.1 h₂
    exact (T.no_triple_point 0 1 2 (by decide) (by decide) (by decide) i j l).le ⟨⟨hi, hj⟩, hl⟩
  · obtain ⟨⟩ := T
    unfold FarFloer.Signs.moveTriple
    congr
    funext i
    fin_cases i <;> rfl

end Published2.Links.MultiDiagram

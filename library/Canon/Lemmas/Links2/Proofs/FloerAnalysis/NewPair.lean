/-
The pairs of circles that the proofs add to a pointed diagram and the official new pairs.
-/
import Canon.Lemmas.Links2.FreeStabilisation.SmallPair

/-!
# New pairs of circles for a pointed diagram

The proofs add a lower circle, an upper circle and a basepoint to a pointed Heegaard diagram, the
new lower circle missing the old upper circles.  These are the official new pairs of circles whose
lower circle misses the old upper circles, and the enlarged diagrams are the same.

## Main definitions

* `Published2.Links.FreeStabilisation.pairDataEquiv`: the pairs of circles agree.

## Main results

* `Published2.Links.FreeStabilisation.diagram_pairDataEquiv`: the enlarged diagrams agree.
-/

open FloerAnalysis Matrix Set Published2.AttachingCircles Published2.FreeStabilisation

namespace Published2.Links.FreeStabilisation

variable {D : PointedDiagram}

/-- **The pairs of circles agree**: the circles and the basepoint that the proofs add to a diagram
are the official new pairs whose lower circle misses the old upper circles. -/
def pairDataEquiv (D : PointedDiagram) :
    BP.PairData D ≃ {P : NewPair D // ∀ j, Disjoint (range P.lower) (range (D.upper j))} where
  toFun P := ⟨pairOfData P, P.a_disjoint_upper⟩
  invFun P :=
    { a := P.1.lower
      b := P.1.upper
      p := P.1.w
      a_isSmoothEmbedding := P.1.diagram.lower_isSmoothEmbedding 0
      b_isSmoothEmbedding := P.1.diagram.upper_isSmoothEmbedding 0
      a_disjoint := fun i => P.1.diagram.lower_disjoint (i := 0) (j := i.succ) i.succ_ne_zero.symm
      b_disjoint := fun i => P.1.diagram.upper_disjoint (i := 0) (j := i.succ) i.succ_ne_zero.symm
      a_disjoint_upper := P.2
      transverse := P.1.transverse 0 0
      lower_transverse := fun i => P.1.transverse i.succ 0
      p_notMem := fun h => P.1.diagram.w_notMem 0 <| by
        obtain (h | h) | h | h := h
        · exact Or.inl (mem_iUnion.2 ⟨0, h⟩)
        · exact Or.inr (mem_iUnion.2 ⟨0, h⟩)
        · exact Or.inl (mem_iUnion.2 ((mem_iUnion.1 h).imp' Fin.succ fun _ => id))
        · exact Or.inr (mem_iUnion.2 ((mem_iUnion.1 h).imp' Fin.succ fun _ => id))
      w_notMem := fun m h => P.1.diagram.w_notMem m.succ <|
        h.imp (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨0, h⟩
      p_ne := fun m h => m.succ_ne_zero (P.1.diagram.w_injective h.symm)
      lower_component := by
        simpa only [vecCons, BP.PairData.iUnion_range_cons] using P.1.diagram.lower_component
      upper_component := by
        simpa only [vecCons, BP.PairData.iUnion_range_cons] using P.1.diagram.upper_component }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The enlarged diagrams agree.** -/
theorem diagram_pairDataEquiv (P : BP.PairData D) : (pairDataEquiv D P).1.diagram = P.addPair :=
  rfl

end Published2.Links.FreeStabilisation

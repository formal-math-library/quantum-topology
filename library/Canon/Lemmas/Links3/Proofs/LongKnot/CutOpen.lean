import Canon.Lemmas.Links3.Proofs.Diagram.AbstractDiagrams
import Canon.Lemmas.Links3.Proofs.LongKnot.CutDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Kink
import Canon.Published3.LongKnot.CutOpen

/-!
# Knot diagrams cut open at an arc

The proofs about coloured Jones polynomials cut the code of a knot diagram open at a slot, with the
second end of the cut diagram at this slot.  This is the official long knot diagram that begins at
the other end of the arc.

## Main results

* `Published3.Links.CutDiagram.toLongKnot_cutAt`
-/

namespace Published3.Links.CutDiagram

open AbstractDiagram

variable {D : Canon.UnorientedDiagram}

/-- The code of a knot diagram is that of an official knot diagram. -/
theorem isKnotDiagram_ofCode (hD : D.IsKnotDiagram) : (ofCode D).IsKnotDiagram := by
  have h := hD.numFreeCircles_eq
  by_cases h0 : D.numCrossings = 0
  · exact Or.inl ⟨h0, by rwa [if_pos h0] at h⟩
  · exact Or.inr ⟨h0, by rwa [if_neg h0] at h, fun x y =>
      (hD.generatedSetoid_rel x y).mono fun _ _ => Or.imp Eq.symm Eq.symm⟩

/-- The other end of the arc at a slot, after the cut. -/
theorem pointEquiv_cutStep (x₀ y : Fin D.numCrossings × Fin 4) :
    pointEquiv _ (D.cutStep x₀ (Sum.inl y)) = (ofCode D).cutEnd (D.edge x₀) y := by
  have hx : (ofCode D).edge (D.edge x₀) = x₀ := D.edge_edge x₀
  by_cases h1 : y = x₀
  · rw [h1, Canon.UnorientedDiagram.cutStep_inl_self]
    exact ((if_neg (D.edge_ne x₀).symm).trans (if_pos hx.symm)).symm
  · by_cases h2 : y = D.edge x₀
    · rw [h2, Canon.UnorientedDiagram.cutStep_inl_edge]
      exact (if_pos rfl).symm
    · rw [Canon.UnorientedDiagram.cutStep_inl_of_ne h1 h2]
      exact ((if_neg h2).trans (if_neg fun h => h1 (h.trans hx))).symm

/-- **A knot diagram cut open** at a slot is the official long knot diagram that begins at the other
end of the arc. -/
theorem toLongKnot_cutAt (hD : D.IsKnotDiagram) (x₀ : Fin D.numCrossings × Fin 4) :
    toLongKnot (D.cutAt hD x₀) =
      (ofCode D).cutOpen (isKnotDiagram_ofCode hD) (D.edge x₀) := by
  have h0 : D.numFreeCircles = 0 := by
    rw [hD.numFreeCircles_eq, if_neg fun h => (Fin.cast h x₀.1).elim0]
  have h : (toLongKnot (D.cutAt hD x₀)).arcs = (ofCode D).cutArcs (D.edge x₀) := by
    refine BarNatan.ArcDiagram.ext (fun x => ?_) h0.symm
    rcases x with q | ⟨c, p⟩
    · match q with
      | 0 => rfl
      | 1 =>
        exact congrArg (fun y : Fin D.numCrossings × Fin 4 =>
          (Sum.inr ⟨y.1, y.2⟩ : BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) 2))
          (D.edge_edge x₀).symm
    · exact pointEquiv_cutStep x₀ (c, p)
  exact (LongKnotDiagram.mk.injEq ..).mpr
    ((VirtualTangleDiagram.mk.injEq ..).mpr ⟨rfl, heq_of_eq h, HEq.rfl⟩)

end Published3.Links.CutDiagram

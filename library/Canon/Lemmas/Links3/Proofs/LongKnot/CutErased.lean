import Canon.Lemmas.Links3.Proofs.LongKnot.CutOpen
import Canon.Lemmas.Links3.Proofs.LongKnot.KinkRemoval

/-!
# Knot diagrams without a kink, cut open

The proofs about coloured Jones polynomials cut a knot diagram open where a kink was erased.  The
result is the official long knot diagram cut open next to the kink, with the kink removed.

## Main results

* `Published3.Links.CutDiagram.isKinkRemoval_cutErased`
-/

namespace Published3.Links.CutDiagram

open AbstractDiagram Canon.UnorientedDiagram

variable {D D' : Canon.UnorientedDiagram} {c : Fin D.numCrossings} {s : Fin 4}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- **The knot diagram without the kink**, cut open where the kink was, is the official removal of
the kink from the knot diagram cut open next to the kink. -/
theorem isKinkRemoval_cutErased (hD : D.IsKnotDiagram) (hk : D.IsKink c s)
    (he : D.IsErasure {c} D' e) :
    ((ofCode D).cutOpen (isKnotDiagram_ofCode hD) (D.edge (c, s + 2))).IsKinkRemoval ⟨c, s⟩
      (toLongKnot (cutErased hD hk he)).toVirtualTangleDiagram := by
  have h {L L' : LongKnotDiagram} (h : L = L') {x x'} (hx : HEq x x') {K}
      (H : L.IsKinkRemoval x K) : L'.IsKinkRemoval x' K := by
    subst h
    exact eq_of_heq hx ▸ H
  exact h (toLongKnot_cutAt hD (c, s + 2)) HEq.rfl
    (isKinkRemoval (Canon.UnorientedDiagram.isKinkRemoval_cutErased hD hk he))

end Published3.Links.CutDiagram

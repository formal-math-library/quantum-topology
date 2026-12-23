import Canon.Lemmas.Links3.Proofs.LongKnot.CutDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketDivisibility

/-!
# The circle cut open

The circle without crossings, cut open at one place, is the long knot diagram of the straight line.
-/

namespace Published3.Links.CutDiagram

/-- **The circle cut open** is the trivial long knot diagram. -/
theorem toLongKnot_strand : toLongKnot Canon.CutDiagram.strand = LongKnotDiagram.trivial := by
  have h : (toLongKnot Canon.CutDiagram.strand).arcs = LongKnotDiagram.trivial.arcs :=
    BarNatan.ArcDiagram.ext (fun x => by
      rcases x with q | ⟨c, -⟩
      · fin_cases q <;> rfl
      · exact c.elim0) rfl
  exact (LongKnotDiagram.mk.injEq ..).mpr
    ((VirtualTangleDiagram.mk.injEq ..).mpr ⟨rfl, heq_of_eq h, heq_of_eq (funext fun c => c.elim0)⟩)

end Published3.Links.CutDiagram

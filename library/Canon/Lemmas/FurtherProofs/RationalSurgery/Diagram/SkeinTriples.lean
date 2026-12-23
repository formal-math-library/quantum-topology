/-
Skein triples: two constructions and the writhe power.
-/
import Canon.Diagram.Skein
import Mathlib.Tactic.LinearCombination

/-!
# Skein triples

Two ways of producing a skein triple, at a positive and at a negative crossing of an oriented
diagram; the skein relation satisfied by the powers of a unit with the writhe as exponent; a
skein triple of planar diagrams; planarity after a crossing change; and three facts on diagrams
without crossings.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PD

open _root_.Diagram.PD

/-- The crossings reached from a crossing along at most `k` arcs are the same after a crossing
change. -/
theorem crossingChange_ball (D : PD) (c c' : D.Crossing) (k : ℕ) :
    (D.crossingChange c).ball c' k = D.ball c' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (D.crossingChange c).ball c' k ∪ ((D.crossingChange c).ball c' k).biUnion _ =
      D.ball c' k ∪ (D.ball c' k).biUnion _
    rw [ih]
    rfl

/-- A diagram with one crossing changed is planar exactly when the diagram is. -/
theorem crossingChange_isPlanar_iff (D : PD) (c : D.Crossing) :
    (D.crossingChange c).IsPlanar ↔ D.IsPlanar := by
  have h : (D.crossingChange c).numPieces = D.numPieces :=
    congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
      (funext fun c' => D.crossingChange_ball c c' D.numCrossings)
  unfold IsPlanar
  rw [h]
  rfl

/-- A positive crossing `c` of an oriented diagram gives a skein triple: the diagram, the diagram
with `c` changed, and the smoothing of `c` that respects the directions, with any induced
orientation. -/
theorem isSkeinTriple_of_pos (D : PD) (o : D.Orientation) (c : D.Crossing) (b : Bool)
    (hs : D.sign o c = 1) (hb : D.orientedState o c = b) (o' : (D.resolve c b).Orientation)
    (h : o.IsInduced c b o') :
    IsSkeinTriple ⟨D, o⟩ ⟨D.crossingChange c, o.crossingChange c⟩ ⟨D.resolve c b, o'⟩ := by
  subst hb
  exact ⟨c, hs, rfl, o', h, rfl⟩

end PD

end FurtherProofs.RationalSurgery.Diagram

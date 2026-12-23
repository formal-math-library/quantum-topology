/-
The edges of a projection of a link together with a graph, found by walking along them.
-/
import Canon.Diagram.Linking.Graph
import Canon.Lemmas.Perm.InvolutionPair

/-!
# Walking along the edges of a projection of a link together with a graph

Two darts lie on one edge when a walk along the arcs and straight across the crossings leads from
one to the other, in one of the two directions.  This can be decided.

## Main definitions and results

* `FurtherTheory.GraphPD.acrossPerm`: straight passage across the crossings as a permutation.
* `FurtherTheory.GraphPD.eqvGen_iff_circleRel`: two darts lie on one edge exactly when a walk joins
  them.
-/

open Equiv

namespace FurtherTheory.GraphPD

variable {n t : ℕ}

/-- Passing straight across a crossing twice leads back. -/
theorem across_across (d : Dart n t) : across (across d) = d := by
  have h : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  rcases d with ⟨c, i⟩ | p
  · exact congrArg (fun j => Sum.inl (c, j)) (h i)
  · rfl

/-- Straight passage across the crossings, as a permutation of the darts. -/
def acrossPerm (n t : ℕ) : Perm (Dart n t) := Function.Involutive.toPerm across across_across

/-- Two darts lie on one edge exactly when the walk along the arcs and straight across the crossings
leads from one to the other, or to the other end of its arc. -/
theorem eqvGen_iff_circleRel {arc : Perm (Dart n t)} (h : ∀ d, arc (arc d) = d) (d e : Dart n t) :
    Relation.EqvGen (fun x y => y = arc x ∨ y = across x) d e ↔
      (acrossPerm n t * arc).SameCycle d e ∨ (acrossPerm n t * arc).SameCycle d (arc e) :=
  (InvolutionPair.circleRel_iff_eqvGen (e := arc) (a := acrossPerm n t) h across_across d e).symm

end FurtherTheory.GraphPD

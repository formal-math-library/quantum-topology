/-
A function with the HOMFLY-PT relations does not see the directions of components without
crossings.
-/
import Canon.LinkPoly.Homfly
import Canon.Lemmas.Diagram.LoopsAmong

/-!
# The HOMFLY-PT relations and moves between codes

A function with the HOMFLY-PT relations (`LinkPoly.IsHomflyPT`) is constant along relabellings and
along oriented Reidemeister moves, which keep the directions of the components without crossings
away from the move.  A relabelling may change these directions, so the function is constant along
every move between the codes and the directions at the crossings (`Diagram.PD.IsOrientedMove`),
whatever the directions of the components without crossings.

## Main results

* `LinkPoly.IsHomflyPT.eq_of_isOrientedMove`: the value is kept by a move between the codes.
* `LinkPoly.IsHomflyPT.eq_of_step`: the value is kept by a relabelling or a move between the
  codes.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {P : (Σ D : PD, D.Orientation) → R}

/-- A function with the HOMFLY-PT relations takes the same value on two diagrams one of which is
the other with a curl or a bigon added or with a triangle flipped, the directions at the crossings
being kept, whatever the directions of the components without crossings. -/
theorem IsHomflyPT.eq_of_isOrientedMove (h : IsHomflyPT a z P)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {X Y : Σ D : PD, D.Orientation}
    (hm : PD.IsOrientedMove τ X Y) : P X = P Y := by
  obtain ⟨ld, hld⟩ := hm.exists_loopDir
  exact (h.invariant X (PD.withLoopDir X ld) Fact.out Fact.out
    (Or.inl (PD.isoCarrying_withLoopDir X ld))).trans
    (h.invariant (PD.withLoopDir X ld) Y Fact.out Fact.out (Or.inr ⟨τ, hld⟩))

/-- A function with the HOMFLY-PT relations takes the same value on two diagrams that differ by a
relabelling or by a move between the codes and the directions at the crossings. -/
theorem IsHomflyPT.eq_of_step (h : IsHomflyPT a z P) {X Y : Σ D : PD, D.Orientation}
    (hm : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, PD.IsOrientedMove τ X Y) : P X = P Y :=
  hm.elim (fun hiso => h.invariant X Y Fact.out Fact.out (Or.inl hiso))
    fun ⟨_, hτ⟩ => h.eq_of_isOrientedMove hτ

end LinkPoly

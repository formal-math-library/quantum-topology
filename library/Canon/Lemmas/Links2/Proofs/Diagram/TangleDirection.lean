/-
Directions on the strands of a tangle diagram with four ends, and its orientations.
-/
import Canon.Lemmas.Diagram.RationalTangleJones

/-!
# Directions and orientations of a tangle diagram with four ends

The proofs on the Jones polynomial of rational tangles direct the strands of a tangle diagram with
four ends by a function on its darts, `Diagram.RationalJones.IsDirection`.  The official notion is
`TangleB.PD.Orientation`, which also directs the closed components without crossings.

## Main results

* `isDirection_iff`: the functions are those of the orientations.
* `exists_orientation_equiv`: an orientation is such a function together with a direction of every
  closed component without crossings.
-/

namespace Published2.Links.TangleDirection

open Diagram.RationalJones

variable (T : TangleB.PD 2 2)

/-- A function on the darts of a tangle diagram with four ends directs its strands exactly when it
is the function of an orientation. -/
theorem isDirection_iff (out : T.Dart → Bool) :
    IsDirection T out ↔ ∃ o : T.Orientation, o.out = out :=
  ⟨fun h => ⟨⟨out, h.1, fun x => h.2 x.1 x.2, fun _ => true⟩, rfl⟩,
    fun ⟨o, ho⟩ => ho ▸ ⟨o.out_edge, fun c i => o.out_opp (c, i)⟩⟩

/-- An orientation of a tangle diagram with four ends consists of a function that directs the
strands through the darts and of a direction of every closed component without crossings. -/
theorem exists_orientation_equiv :
    ∃ e : T.Orientation ≃ {out // IsDirection T out} × (Fin T.loops → Bool),
      ∀ o, ((e o).1 : T.Dart → Bool) = o.out ∧ (e o).2 = o.loopDir :=
  ⟨{ toFun := fun o => (⟨o.out, (isDirection_iff T _).2 ⟨o, rfl⟩⟩, o.loopDir)
     invFun := fun p => ⟨p.1, p.1.2.1, fun x => p.1.2.2 x.1 x.2, p.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩

end Published2.Links.TangleDirection

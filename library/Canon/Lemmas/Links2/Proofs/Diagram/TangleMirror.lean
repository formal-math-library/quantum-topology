/-
Tangle diagrams with all crossings changed, and mirror images of link diagrams.
-/
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry

/-!
# The mirror image of a tangle diagram with four ends

The proofs on pretzel knots change every crossing of a tangle diagram with four ends by
`Diagram.flipTangle`.  Officially the crossings of a link diagram are all changed by
`Diagram.PD.mirror`.  A tangle diagram with four ends becomes a link diagram by joining its ends in
two pairs of neighbours.

## Main results

* `closeUp_flipTangle`: for every way of joining the ends, the closure of the changed tangle diagram
  is the mirror image of the closure of the tangle diagram.
* `closeUp_eq_mirror_iff`: among the tangle diagrams with given arcs the changed one is the only one
  with this property.
-/

namespace Published2.Links.TangleMirror

open Diagram

variable (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} (h : [e₁, e₁', e₂, e₂'].Nodup)
  (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)

/-- Joining the ends of a tangle diagram commutes with changing every crossing. -/
theorem closeUp_flipTangle :
    closeUp (flipTangle T) e₁ e₁' e₂ e₂' h hadj = (closeUp T e₁ e₁' e₂ e₂' h hadj).mirror := by
  show _ = ({ closeUp T e₁ e₁' e₂ e₂' h hadj with
    isOver := fun d => !(closeUp T e₁ e₁' e₂ e₂' h hadj).isOver d, isOver_rot := _ } : PD)
  unfold closeUp flipTangle
  congr 1
  funext d
  show (decide (d.2 = 1 ∨ d.2 = 3) == !T.oddOver d.1) =
    !(decide (d.2 = 1 ∨ d.2 = 3) == T.oddOver d.1)
  cases decide (d.2 = 1 ∨ d.2 = 3) <;> cases T.oddOver d.1 <;> rfl

/-- Among the diagrams with the arcs of a tangle diagram `T`, the one with every crossing changed is
the only one whose closure is the mirror image of that of `T`. -/
theorem closeUp_eq_mirror_iff (b : Fin T.numCrossings → Bool) :
    closeUp { T with oddOver := b } e₁ e₁' e₂ e₂' h hadj = (closeUp T e₁ e₁' e₂ e₂' h hadj).mirror ↔
      { T with oddOver := b } = flipTangle T := by
  refine ⟨fun he => ?_, fun he => by rw [he, closeUp_flipTangle]⟩
  have hb : b = fun c => !T.oddOver c := by
    have hover : ∀ D D' : PD, D = D' → ∀ (hn : D.numCrossings = D'.numCrossings) (c : D.Crossing),
        D.oddOver c = D'.oddOver (Fin.cast hn c) := by
      rintro D _ rfl _ c
      rfl
    funext c
    have := hover _ _ (he.trans (closeUp_flipTangle T h hadj).symm) rfl c
    simpa [closeUp, PD.oddOver, PD.overOfOdd, flipTangle] using this
  subst hb
  rfl

end Published2.Links.TangleMirror

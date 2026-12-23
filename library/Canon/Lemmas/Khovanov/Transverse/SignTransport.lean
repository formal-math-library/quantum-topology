/-
Signs and degrees under correspondences of oriented diagrams.
-/
import Canon.Lemmas.Khovanov.Transverse.ShiftedClass

/-!
# Signs and degrees of the oriented resolution under correspondences

A correspondence of two crossings that keeps over strands and directions, up to a rotation of the
four ends, keeps the sign; and relabelled diagrams with corresponding directions have the same
writhe and the same bidegree of the oriented resolution with all labels `x`.

## Main results

* `Diagram.PD.sign_eq_of_rotate`: equal signs.
* `KhovanovB.writhe_sub_numCircles_of_isIsoVia`: equal writhe less Seifert circles.
-/

namespace Diagram.PD

variable {D D' : PD}

/-- Crossings whose ends correspond by a rotation, with their over strands and directions, have
the same sign. -/
theorem sign_eq_of_rotate (o : D.Orientation) (o' : D'.Orientation) (c : D.Crossing)
    (c' : D'.Crossing) (ρ : ZMod 4) (hover : ∀ t, D'.isOver (c', t + ρ) = D.isOver (c, t))
    (hout : ∀ t, o'.out (c', t + ρ) = o.out (c, t)) : D'.sign o' c' = D.sign o c := by
  have h0 := hover 0
  have a0 := hout (0 - ρ)
  have a1 := hout (1 - ρ)
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  rw [sub_add_cancel] at a0 a1
  rw [isOver_eq, isOver_eq] at h0
  unfold sign
  rw [a0, a1]
  clear a0 a1 hout hover
  have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 ρ with rfl | rfl | rfl | rfl <;>
    revert h0 <;> cases D.oddOver c <;> cases D'.oddOver c' <;> intro h0 <;>
      first
      | exact absurd h0 (by decide)
      | (simp only [show (0 : ZMod 4) - 1 = 3 from rfl, show (1 : ZMod 4) - 2 = 3 from rfl,
          show (0 : ZMod 4) - 2 = 2 from rfl, show (0 : ZMod 4) - 3 = 1 from rfl,
          show (1 : ZMod 4) - 3 = 2 from rfl, sub_zero, sub_self, h2, h3] <;>
          cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl)

end Diagram.PD

namespace KhovanovB

open Diagram

/-- Relabelled diagrams with corresponding directions have the same writhe less the number of
Seifert circles. -/
theorem writhe_sub_numCircles_of_isIsoVia {D D' : PD} {f : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' f r) (o : D.Orientation) (o' : D'.Orientation)
    (ho : ∀ d, o'.out d = (h.mapOrientation o).out d) :
    D'.writhe o' - (D'.numCircles (D'.seifertResolution o') : ℤ) =
      D.writhe o - D.numCircles (D.seifertResolution o) := by
  rw [numCircles_seifertResolution_of_isIsoVia h o o' ho, LinkPoly.writhe_eq_sub,
    LinkPoly.writhe_eq_sub, card_filter_sign_of_isIsoVia h o o' ho,
    card_filter_sign_of_isIsoVia h o o' ho]

end KhovanovB

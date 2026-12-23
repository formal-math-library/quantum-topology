import Canon.Published3.PolyhedralGluing.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# A ball with three edges between two poles

* `Published3.PolyhedralGluing.Theta.ball`: a ball whose boundary sphere is cut into three faces by
  three edges from the north pole to the south pole, numbered from west to east.
* `Published3.PolyhedralGluing.Theta.disc`: the disc bounded by the equator.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.PolyhedralGluing.Theta

/-- A ball with three faces, none of which is glued.  The side `(i, true)` is the edge `i` from the
north pole to the south pole; seen from outside it has the face east of the edge on its left. -/
def ball : PolyhedralGluing (ZMod 3 × Bool) where
  next :=
    { toFun := fun d => if d.2 then (d.1 + 1, false) else (d.1 - 1, true)
      invFun := fun d => if d.2 then (d.1 + 1, false) else (d.1 - 1, true)
      left_inv := by rintro ⟨i, _ | _⟩ <;> simp
      right_inv := by rintro ⟨i, _ | _⟩ <;> simp }
  flip := (Equiv.refl _).prodCongr Equiv.boolNot
  glue := 1
  flip_flip := by decide
  flip_ne := by decide
  glue_glue _ := rfl
  next_glue_next _ h := absurd rfl h
  not_sameCycle_glue _ h := absurd rfl h

/-- The disc bounded by the equator, which crosses every edge once. -/
def disc : ball.Surface where
  count _ := 1
  arc p := ⟨ball.next p.1, p.2⟩
  count_flip _ := rfl
  count_glue _ := rfl
  arc_arc := by
    rintro ⟨⟨i, _ | _⟩, j⟩ <;> simp [ball]
  arc_ne := by decide
  sameCycle_arc _ := Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  arc_glue _ h := absurd rfl h
  passes_arc := by
    rintro ⟨d, i⟩ q ⟨k, hk, h₁, h₂⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl | hk : k = 1 ∨ 2 ≤ k := by omega
    · exact absurd (congrArg (fun x : Place fun _ : ZMod 3 × Bool => 1 => x.2.1) h₁)
        (Nat.succ_ne_zero _).symm
    · exact absurd rfl (h₂ 2 hk)

end Published3.PolyhedralGluing.Theta

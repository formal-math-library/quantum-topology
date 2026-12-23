import Canon.Published3.PolyhedralGluing.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Bool

/-!
# A ball with two opposite faces glued

* `Published3.PolyhedralGluing.Pinched.gluing`: a ball whose boundary sphere is cut into four faces
  by four edges between two poles.  Two opposite faces are glued so that each pole is glued to
  itself.  The result is no manifold at the poles.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.PolyhedralGluing.Pinched

/-- The side that follows a side `(i, b)`. -/
private def next : Equiv.Perm (Fin 4 × Bool) where
  toFun d := if d.2 then (d.1 + 1, false) else (d.1 - 1, true)
  invFun d := if d.2 then (d.1 + 1, false) else (d.1 - 1, true)
  left_inv := by decide
  right_inv := by decide

/-- The side to which a side `(i, b)` is glued. -/
private def glue (d : Fin 4 × Bool) : Fin 4 × Bool :=
  if d.2 ↔ 2 ∣ d.1.1 then (if d.2 then d.1 - 1 else d.1 + 1, !d.2) else d

/-- The edge west of the face on the left of a side `(i, b)`. -/
private def face (d : Fin 4 × Bool) : Fin 4 :=
  if d.2 then d.1 else d.1 - 1

private theorem face_next : ∀ d, face (next d) = face d := by decide

private theorem face_glue : ∀ d, glue d ≠ d → face (glue d) ≠ face d := by decide

/-- A ball with four edges from the north pole to the south pole, numbered from west to east, and
four faces, two of which are glued: the face east of the edge `0` and the face east of the edge
`2`.  The side `(i, true)` is the edge `i` from the north pole to the south pole; seen from outside
it has the face east of the edge on its left. -/
def gluing : PolyhedralGluing (Fin 4 × Bool) where
  next := next
  flip := (Equiv.refl _).prodCongr Equiv.boolNot
  glue := Function.Involutive.toPerm glue (show ∀ _, _ from by decide)
  flip_flip := by decide
  flip_ne := by decide
  glue_glue := by decide
  next_glue_next := by decide
  not_sameCycle_glue d h hd := by
    obtain ⟨n, hn⟩ := hd.exists_nat_pow_eq
    refine face_glue d h ((congrArg face hn).symm.trans ?_)
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, face_next, ih]

end Published3.PolyhedralGluing.Pinched

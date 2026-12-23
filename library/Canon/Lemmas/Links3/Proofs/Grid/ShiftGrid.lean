import Canon.KnotFloer.Tau.Proofs.TorusGrid
import Canon.Published3.Grid.Symmetry
import Canon.Published3.Grid.TorusGrid

/-!
# Grid diagrams of torus links and their mirror images

`Grid.Diagram.shiftGrid p q` has its `O`s on the diagonal and its `X`s `q` rows above them; the
official `Published3.Grid.torusGrid p q` has its `O`s on the other diagonal and its `X`s `q` rows
below them.

## Main results

* `Published3.Links.ShiftGrid.shiftGrid_eq`: the two are reflections of each other in a horizontal
  line.
* `Published3.Links.ShiftGrid.val_shiftGrid_eq`: so the first is the official diagram for `q`, `p`
  reflected in a vertical line.
-/

namespace Published3.Links.ShiftGrid

open Published3.Grid

variable (p q : ℕ) [NeZero p] [NeZero q]

/-- **Agreement up to a reflection.**  With the rows in the reverse order the official diagram is
the diagram with the shifted `X`s. -/
theorem shiftGrid_eq :
    (Grid.Diagram.shiftGrid p q (NeZero.pos p) (NeZero.pos q)).O =
        (torusGrid p q).O.trans Fin.revPerm ∧
      (Grid.Diagram.shiftGrid p q (NeZero.pos p) (NeZero.pos q)).X =
        (torusGrid p q).X.trans Fin.revPerm :=
  ⟨Equiv.ext fun i => (Fin.rev_rev i).symm, Equiv.ext fun _ => (Fin.rev_rev _).symm⟩

/-- The diagram with the shifted `X`s is the official diagram of the torus link `T(q, p)`, reflected
in a vertical line. -/
theorem val_shiftGrid_eq (i : Fin (p + q)) :
    ((Grid.Diagram.shiftGrid p q (NeZero.pos p) (NeZero.pos q)).O i : ℕ) =
        (reflect (torusGrid q p)).O (i.cast (add_comm p q)) ∧
      ((Grid.Diagram.shiftGrid p q (NeZero.pos p) (NeZero.pos q)).X i : ℕ) =
        (reflect (torusGrid q p)).X (i.cast (add_comm p q)) := by
  constructor
  · change (i : ℕ) = ((i.cast (add_comm p q)).rev.rev : ℕ)
    rw [Fin.rev_rev, Fin.val_cast]
  rw [Grid.Diagram.val_shiftGrid_X]
  change _ = (((finRotate (q + p) ^ p) (i.cast (add_comm p q)).rev).rev : ℕ)
  rw [Fin.val_rev, val_finRotate_pow, Fin.val_rev, Fin.val_cast]
  have := i.isLt
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Published3.Links.ShiftGrid

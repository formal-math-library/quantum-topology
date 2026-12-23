import Canon.Lemmas.Links3.PolyhedralGluing.Reachable
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin

/-!
# A cell whose surface is a torus

* `Published3.PolyhedralGluing.TorusCell.cell`: one cell with one face, a square whose opposite
  sides are the same edge.
* `Published3.PolyhedralGluing.TorusCell.meridian`: a disc whose boundary does not cut the torus
  into two parts.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.PolyhedralGluing.TorusCell

/-- A cell whose surface is a torus, cut along two loops into a square. -/
def cell : PolyhedralGluing (Fin 4) where
  next := finRotate 4
  flip := Function.Involutive.toPerm (fun d => d + 2) (show ∀ _, _ from by decide)
  glue := 1
  flip_flip := by decide
  flip_ne := by decide
  glue_glue _ := rfl
  next_glue_next _ h := absurd rfl h
  not_sameCycle_glue _ h := absurd rfl h

/-- A disc whose boundary crosses one of the loops once. -/
def meridian : cell.Surface where
  count d := if 2 ∣ d.1 then 1 else 0
  arc p := p.reverse cell.flip (by decide)
  count_flip := by decide
  arc_arc := by decide
  arc_ne := by decide
  sameCycle_arc p := ⟨2, by revert p; decide⟩
  passes_arc := cell.passes_arc_of_pair (fun p => ⟨2, by revert p; decide⟩) (by decide)
  count_glue _ := rfl
  arc_glue _ h := absurd rfl h

end Published3.PolyhedralGluing.TorusCell

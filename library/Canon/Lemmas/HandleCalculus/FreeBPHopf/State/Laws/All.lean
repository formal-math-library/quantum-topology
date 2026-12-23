/-
The laws of the operations on layered states, gathered.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Commute
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Doubling
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Erasing
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Joining
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Turns

/-!
# The operations on layered states satisfy the laws of layered states

* `HandleCalculus.FreeBP.OpsData.layeredLaws`: the laws follow from the identities of the chord
  operations.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- The operations on layered states satisfy the laws of layered states when the chord operations
satisfy their identities. -/
theorem layeredLaws (hd : OpsLaws d) (A : C) : LayeredLaws (d.layeredOps A) where
  mate_mate s _ hx := (d.mate_spec s hx).2.1
  size_act := d.size_act
  size_dbl := d.size_dbl
  size_erase := d.size_erase
  mate_cross := d.mate_cross
  mate_act_apart := d.mate_act_apart
  mate_cup := d.mate_cup
  mate_cap := d.mate_cap
  mate_dbl := d.mate_dbl
  mate_erase := d.mate_erase
  act_act := d.act_act hd
  cross_inv := d.cross_inv
  braid := d.braid
  cup_slide := d.cup_slide
  lam_slide := d.lam_slide
  cap_slide := d.cap_slide hd
  zigzag_left := d.zigzag_left hd
  zigzag_right := d.zigzag_right hd
  kink_side := d.kink_side hd
  cap_lam := d.cap_lam hd
  lam_absorb := d.lam_absorb hd
  lam_turn := d.lam_turn hd
  dbl_act := d.dbl_act
  erase_act := d.erase_act
  dbl_cross_left := d.dbl_cross_left
  dbl_cross_left' := d.dbl_cross_left'
  dbl_cross_right := d.dbl_cross_right
  dbl_cup := d.dbl_cup hd
  dbl_assoc := d.dbl_assoc hd
  dbl_twist := d.dbl_twist hd
  dbl_cap_left := d.dbl_cap_left hd
  dbl_cap_right := d.dbl_cap_right hd
  dbl_close := d.dbl_close hd
  erase_dbl_outer := d.erase_dbl_outer hd
  erase_dbl_inner := d.erase_dbl_inner hd
  erase_cross_left := d.erase_cross_left
  erase_cross_left' := d.erase_cross_left'
  erase_cross_right := d.erase_cross_right
  erase_cup := d.erase_cup hd
  dbl_dbl := d.dbl_dbl
  erase_dbl := d.erase_dbl
  erase_erase := d.erase_erase
  dbl_merge_separate := d.dbl_merge_separate hd
  dbl_merge_nested := d.dbl_merge_nested hd
  dbl_merge_linked := d.dbl_merge_linked hd
  erase_merge_separate := d.erase_merge_separate hd
  erase_merge_linked := d.erase_merge_linked hd

end OpsData

end HandleCalculus.FreeBP

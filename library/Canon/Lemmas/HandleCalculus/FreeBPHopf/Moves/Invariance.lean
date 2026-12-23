/-
Invariance of the operation of a diagram under 2-deformations.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Marked
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Rings

/-!
# Invariance under 2-deformations

The operation of a diagram on layered states depends on its class in the category of Kirby tangles
alone.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.sem_of_twoDeformation`: invariance under the moves.
-/

open Kirby

namespace HandleCalculus.FreeBP.LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

/-- Diagrams related by a 2-deformation operate alike. -/
theorem sem_of_twoDeformation {a b : ℕ} {f g : KirbyDiagram a b}
    (h : KirbyDiagram.TwoDeformation f g) : O.Sem f g := by
  induction h with
  | refl f => exact fun l s _ => rfl
  | symm _ ih => exact fun l s hl => (ih l s hl).symm
  | trans _ _ ih₁ ih₂ => exact fun l s hl => (ih₁ l s hl).trans (ih₂ l s hl)
  | comp_congr _ _ ih₁ ih₂ => exact L.sem_comp_congr ih₁ ih₂
  | tensor_congr _ _ ih₁ ih₂ => exact L.sem_tensor_congr ih₁ ih₂
  | id_comp f => exact fun l s _ => by rw [O.op_comp, O.op_id]
  | comp_id f => exact fun l s _ => by rw [O.op_comp, O.op_id]
  | assoc f g h => exact fun l s _ => by simp only [O.op_comp]
  | tensor_id a b => exact fun l s _ => by simp only [O.op_tensor, O.op_id]
  | tensor_comp f g f' g' =>
    intro l s hl
    have hs := L.size_op f (l := l) (s := s) (by omega)
    simp only [O.op_comp, O.op_tensor]
    rw [L.op_op g f' l _ (by omega)]
  | tensor_assoc f g h =>
    intro l s _
    simp only [O.op_comp, O.op_tensor, O.op_strands, Nat.add_assoc]
  | zero_tensor f =>
    intro l s _
    simp only [O.op_comp, O.op_tensor, O.op_strands, O.op_id, Nat.add_zero]
  | tensor_zero f => exact fun l s _ => by rw [O.op_tensor, O.op_id]
  | crossing_inv a b =>
    intro l s hl
    rw [O.op_comp, O.op_crossing, O.op_crossingInv, O.op_id]
    exact L.runProg_bundle_inv true b a l s (by omega)
  | inv_crossing a b =>
    intro l s hl
    rw [O.op_comp, O.op_crossing, O.op_crossingInv, O.op_id]
    exact L.runProg_bundle_inv false a b l s (by omega)
  | crossing_natural f g =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_crossing]
    exact L.bundle_natural true (fits_diagProg f) (fits_diagProg g) l s (by omega)
  | crossing_add_right a b c =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_strands, O.op_id, O.op_crossing]
    exact L.runProg_bundle_add_right true b c a l s (by omega)
  | crossing_add_left a b c =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_strands, O.op_id, O.op_crossing]
    exact O.runProg_bundle_add_left true a c b l s
  | zigzag_left =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_id, O.op_cup, O.op_cap]
    exact L.zigzag_left l s (by omega)
  | zigzag_right =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_id, O.op_cup, O.op_cap]
    exact L.zigzag_right l s (by omega)
  | kink_side =>
    intro l s hl
    rw [O.op_bundleKink, O.runProg_nestedCap_one, O.runProg_bundle_one_one]
    simp only [KirbyDiagram.kinkLeft, O.op_comp, O.op_tensor, O.op_id, O.op_cup, O.op_cap,
      O.op_crossing, O.runProg_bundle_one_one]
    exact L.kink_side l s (by omega)
  | ring_crossing a b =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_id, O.op_crossing, O.runProg_bundle_one_one]
    exact L.ring_cross true a b l s hl
  | ring_turn n =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_id]
    simp only [LayeredOps.op, diagProg_nestedCap]
    exact L.ring_turn n l s hl
  | ring_push_cap a b =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_id, O.op_cap]
    exact L.ring_push_cap a b l s hl
  | ring_push_cup a b =>
    intro l s hl
    simp only [O.op_comp, O.op_tensor, O.op_id, O.op_cup]
    exact L.ring_push_cup a b l s hl
  | cancel_pair T => exact L.ringedClosure_sem T
  | slide T => exact L.slid_sem T

end HandleCalculus.FreeBP.LayeredLaws

/-
2-deformations of diagrams are 2-equivalences of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ClosedMoves
import Canon.Lemmas.Kirby.EmbeddedTangle.Crossing
import Canon.Lemmas.Kirby.EmbeddedTangle.RingCrossing
import Canon.Lemmas.Kirby.EmbeddedTangle.RingPush
import Canon.Lemmas.Kirby.EmbeddedTangle.RingTurn

/-!
# 2-deformations of diagrams and of Kirby tangles

Every 2-deformation of diagrams is a 2-equivalence of the Kirby tangles in their classes.  So the
Kirby tangles in the cube up to 2-equivalence have all relations of the category of Kirby tangles.

## Main results

* `Kirby.Ends.besideHom_comp_braiding`: Kirby tangles that stand side by side pass each other.
* `Kirby.CubeTangle.related_of_twoDeformation`: 2-deformations of diagrams.
-/

open CategoryTheory MonoidalCategory Function Metric Set TangleB FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby

open CubeTangle Ends

/-- **The crossing is natural**: Kirby tangles that stand side by side pass each other. -/
theorem Ends.besideHom_comp_braiding {X Y X' Y' : Ends} (f : X ⟶ Y) (g : X' ⟶ Y') {a b c d : ℕ}
    (hX : X.points.card = a) (hY : Y.points.card = b) (hX' : X'.points.card = c)
    (hY' : Y'.points.card = d) (h₁ h₂ h₃ h₄) :
    besideHom f g ≫ plain (β_ (bundle b) (bundle d)).hom h₁ h₂ =
      plain (β_ (bundle a) (bundle c)).hom h₃ h₄ ≫ besideHom g f := by
  subst hX hY hX' hY'
  obtain ⟨K, rfl⟩ := exists_classOf_eq f
  obtain ⟨K', rfl⟩ := exists_classOf_eq g
  obtain ⟨H, h⟩ := exists_isHalves_beside K K'
  obtain ⟨H', h'⟩ := exists_isHalves_beside K' K
  obtain ⟨S, S', hS, hS', e⟩ := exists_isIsotopic_crossing h h'
  obtain ⟨L, hL⟩ := exists_isStack H S
  obtain ⟨R, hR⟩ := exists_isStack S' H'
  rw [← classOf_eq_besideHom h, ← classOf_eq_besideHom h', ← classOf_eq_plain hS,
    ← classOf_eq_plain hS', ← classOf_eq_comp hL, ← classOf_eq_comp hR]
  exact classOf_eq_iff.2 (e L R hL hR).twoEquivalent

namespace CubeTangle

variable {a b c d : ℕ}

/-- Diagrams that stand side by side pass each other. -/
theorem related_crossing_natural (f : KirbyDiagram a b) (g : KirbyDiagram c d) : Related
    ((f.tensor g).comp (.crossing b d)) ((KirbyDiagram.crossing a c).comp (g.tensor f)) := by
  have hs (m n : ℕ) : ((standard m).beside (standard n)).points.card = m + n := by
    rw [card_beside, card_standard, card_standard]
  have h := besideHom_comp_braiding f.eval g.eval (card_standard a) (card_standard b)
    (card_standard c) (card_standard d) (hs b d) (hs d b) (hs a c) (hs c a)
  refine related_iff.2 ?_
  simpa [KirbyDiagram.eval] using congrArg (fun k =>
    spacer ((card_standard _).trans (hs a c).symm) ≫ k ≫
      spacer ((hs d b).trans (card_standard _).symm)) h

/-- Words that are equal by the relations of undotted tangles have related diagrams. -/
theorem related_of_congr {v w : PROB.Word Turn a b} (h : PROB.Congr TurnRelation v w) :
    Related (diagram v) (diagram w) := by
  rw [related_iff, KirbyDiagram.eval_diagram, KirbyDiagram.eval_diagram,
    PROB.Presented.homMk_sound h]

/-- A curl may be drawn on both sides of a strand. -/
theorem related_kink_side : Related (KirbyDiagram.bundleKink true 1) KirbyDiagram.kinkLeft := by
  have h : KirbyDiagram.kinkLeft.IsUndotted :=
    (KirbyDiagram.isUndotted_cup.tensor (KirbyDiagram.isUndotted_id 1)).comp
      (((KirbyDiagram.isUndotted_id 1).tensor
        (KirbyDiagram.isUndotted_bundleCrossing true 1 1)).comp
          (KirbyDiagram.isUndotted_cap.tensor (KirbyDiagram.isUndotted_id 1)))
  refine related_of_undot_eq (KirbyDiagram.isUndotted_bundleKink _ _) h
    (Eq.trans ?_ (PROB.Presented.homMk_sound (R := TurnRelation) (.rel .kink_side)))
  simp only [KirbyDiagram.bundleKink, undot, KirbyDiagram.undot_nestedCup,
    KirbyDiagram.undot_nestedCap, minima_one, maxima_one, undot_strands]
  exact congrArg₂ (· ≫ ·) (Category.comp_id _) (congrArg (_ ≫ ·) (Category.id_comp _))

open KirbyDiagram in
/-- **2-deformations of diagrams** do not change the class of Kirby tangles in the cube. -/
theorem related_of_twoDeformation {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    Related f g := by
  induction h with
  | refl f => exact .refl f
  | symm _ h => exact h.symm
  | trans _ _ h h' => exact h.trans h'
  | comp_congr _ _ h h' => exact h.comp h'
  | tensor_congr _ _ h h' => exact h.tensor h'
  | id_comp f => exact related_id_comp f
  | comp_id f => exact related_comp_id f
  | assoc f g h => exact related_assoc f g h
  | tensor_id a b => exact related_tensor_id a b
  | tensor_comp f g f' g' => exact related_tensor_comp f g f' g'
  | tensor_assoc f g h => exact related_tensor_assoc f g h
  | zero_tensor f => exact related_zero_tensor f
  | tensor_zero f => exact related_tensor_zero f
  | crossing_inv a b => exact related_of_congr (.braid_inv a b)
  | inv_crossing a b => exact related_of_congr (.inv_braid a b)
  | crossing_natural f g => exact related_crossing_natural f g
  | crossing_add_right a b c =>
    simpa only [diagram, diagram_cast] using related_of_congr (.braid_add_right a b c)
  | crossing_add_left a b c =>
    simpa only [diagram, diagram_cast] using related_of_congr (.braid_add_left a b c)
  | zigzag_left => exact related_of_congr (.rel .zigzag_left)
  | zigzag_right => exact related_of_congr (.rel .zigzag_right)
  | kink_side => exact related_kink_side
  | ring_crossing a b => exact related_ring_crossing a b
  | ring_turn n => exact related_ring_turn n
  | ring_push_cap a b => exact related_ring_push_cap a b
  | ring_push_cup a b => exact related_ring_push_cup a b
  | cancel_pair T => exact related_cancel_pair T
  | slide T => exact related_slide T

end CubeTangle

end Kirby

end

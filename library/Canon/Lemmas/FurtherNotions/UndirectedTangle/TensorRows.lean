/-
Juxtaposed framed tangles without directions are drawn by diagrams side by side.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Drawn
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Juxtaposition of framed tangles by diagrams

The juxtaposition of two framed tangles without directions is drawn by their diagrams side by side,
the right one on top.

## Main results

* `FurtherNotions.UndirectedTangle.tensor_ofRows_ofRows`: the juxtaposition of two diagrams.
* `FurtherNotions.UndirectedTangle.strands_tensor_ofRows`: vertical strands on the left of a diagram.
-/

open Autonomous.WordCat (Slab IsPath)
open Diagram Diagram.Sliced
open FurtherTheory.CylinderValues (slabPicture)
open TangleB (FramedHom)
open TangleB.FramedHom (stacking)
open TangleB.RibbonCat (ofList ofWord ofWord_append ofWord_map_addLeft ofWord_map_addRight)
open scoped CategoryTheory.MonoidalCategory

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {m n m' n' : ℕ} {w w' : List (List Elementary)}

/-- **Diagrams side by side draw juxtaposed tangles.** -/
theorem tensor_ofRows_ofRows (h : IsSliced w m n) (h' : IsSliced w' m' n') :
    ∃ H : IsSliced (w'.map (pad n 0) ++ w.map (pad 0 m')) (m + m') (n + n'),
      tensor (ofRows w h) (ofRows w' h') = ofRows _ H := by
  have H : IsSliced (w'.map (pad n 0) ++ w.map (pad 0 m')) (m + m') (n + n') :=
    isSliced_stack (isSliced_padded h' n 0) (by simpa using isSliced_padded h 0 m')
  refine ⟨H, ?_⟩
  obtain ⟨u, v, W, hW, e, rfl, rfl⟩ := exists_slabs h
  obtain ⟨u', v', W', hW', e', rfl, rfl⟩ := exists_slabs h'
  have hp := (hW.addRight u').append (hW'.addLeft v)
  have hs : (W.map (Slab.addRight u') ++ W'.map (Slab.addLeft v)).map slabPicture =
      pictures (w'.map (pad v.length 0) ++ w.map (pad 0 u'.length)) := by
    rw [pictures_append, pictures_map_pad, pictures_map_pad, ← e, ← e']
    simp [slabPicture, wider, Slab.addLeft, Slab.addRight, Function.comp_def]
  have hc : stacking.wordClass _ hp =
      FramedHom.tensor (stacking.wordClass W hW) (stacking.wordClass W' hW') := by
    rw [← stacking.real_ofWord, ← stacking.real_ofWord, ← stacking.real_ofWord]
    exact (congrArg stacking.real (CategoryTheory.MonoidalCategory.tensorHom_def _ _).symm).trans
      (stacking.real_tensorHom (ofWord W hW) (ofWord W' hW'))
  rw [ofRows_eq h e hW rfl rfl, ofRows_eq h' e' hW' rfl rfl, tensor_ofClass,
    ofRows_eq H hs hp (by simp) (by simp), hc]

/-- Vertical strands on the left of a diagram. -/
theorem strands_tensor_ofRows (l : ℕ) (h : IsSliced w m n) :
    ∃ H : IsSliced (w.map (pad l 0)) (l + m) (l + n),
      tensor (strands l) (ofRows w h) = ofRows _ H := by
  obtain ⟨H, e⟩ := tensor_ofRows_ofRows (w := []) (m := l) (n := l) rfl h
  rw [ofRows_nil] at e
  have e' : w.map (pad l 0) ++ [].map (pad 0 m) = w.map (pad l 0) := by simp
  exact ⟨e' ▸ H, e.trans (by congr 1)⟩

end FurtherNotions.UndirectedTangle

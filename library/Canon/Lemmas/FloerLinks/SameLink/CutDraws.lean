/-
A cut diagram is drawn where the diagram is.
-/
import Canon.Lemmas.FloerLinks.SameLink.Cut
import Canon.Lemmas.FloerLinks.SameLink.Refinement

/-!
# Drawings by cut diagrams

The pieces of a cut diagram are carried onto themselves inside their segments, so every placement
of a diagram on a link places each of its cut diagrams on the link.

## Main results

* `FloerLinks.SameLink.isCarriedInto_cut`: the pieces inside their segments.
* `FloerLinks.SameLink.draws_cutDiagram`: the drawing.
-/

open Set AffineMap GlFoam FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}

/-- A parameter of a piece. -/
theorem IsCuts.lineMap_mem (hS : IsCuts D S) (q : Fin (cutPieces D S).card) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : lineMap (start q) (stop q) t ∈ Icc (start q) (stop q) := by
  rw [← segment_eq_Icc (hS.piece_spec q).2.2.2.2.1.le, segment_eq_image_lineMap]
  exact mem_image_of_mem _ ht

/-- A point of a piece is one of its segment. -/
theorem lineMap_point (e : Fin D.numEdges) (a b t : ℝ) :
    lineMap (point D e a) (point D e b) t = point D e (lineMap a b t) :=
  ((lineMap (D.tail e) (D.head e) : ℝ →ᵃ[ℝ] ℝ × ℝ).apply_lineMap a b t).symm

/-- Each piece lies forwards in its segment. -/
theorem isCarriedInto_cut (hS : IsCuts D S) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    IsCarriedInto D (cutDiagram D S hS) h h parent (fun q => lineMap (start q) (stop q))
      (Equiv.refl _) where
  continuous _ := (AffineMap.lineMap_continuous).continuousOn
  strictMono q a _ b _ hab := by
    simp only [lineMap_apply_module', smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right hab (sub_pos.2 (hS.piece_spec q).2.2.2.2.1)]
  mapsTo q _ ht := hS.Icc_subset q (hS.lineMap_mem q ht)
  apply_eq q t _ := congrArg h (lineMap_point (parent q) (start q) (stop q) t)
  fits q q' hf := by
    obtain rfl := hS.start_injective (hf.trans (hS.point_start_nextPiece q).symm)
    simp only [lineMap_apply_zero, lineMap_apply_one]
    unfold IsCuts.nextPiece
    split_ifs with h1
    · rw [parent_pieceFrom, start_pieceFrom]
      exact Or.inr ⟨D.tail_succEdge _, h1, rfl⟩
    · rw [parent_pieceFrom, start_pieceFrom]
      exact Or.inl ⟨rfl, rfl⟩
  covers e x hx := by
    obtain ⟨q, hq, hm⟩ := exists_piece hS e hx
    rw [← segment_eq_Icc (hS.piece_spec q).2.2.2.2.1.le, segment_eq_image_lineMap] at hm
    obtain ⟨t, ht, he⟩ := hm
    exact ⟨q, t, ht, hq, he⟩
  over c := hS.parent_overPiece c
  under c := hS.parent_underPiece c

/-- A cut diagram is drawn by the placement of the diagram. -/
theorem draws_cutDiagram {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hS : IsCuts D S) (hd : Draws D L h) :
    Draws (cutDiagram D S hS) L h :=
  (isCarriedInto_cut hS h).draws hd.1 hd

end FloerLinks.SameLink

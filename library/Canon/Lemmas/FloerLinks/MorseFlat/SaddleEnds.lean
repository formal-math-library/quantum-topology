/-
The surgered diagrams of a saddle against the drawing they come from.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSurgery
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# The surgered diagrams in their surroundings

A surgered diagram agrees outside the disc with the drawing it is made from, and its segments in
the disc end inside or where segments from outside go on.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.agreeOutside_left`: agreement with the drawing.
* `FloerLinks.MorseFlat.SquareInDisc.touchesRimAtEnds_surgered`: the rim is met at ends.
-/

open Set FoamCat GlFoam
open FloerLinks.MovePlacement (Piece)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat.SquareInDisc

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 n} {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {S : SquareInDisc} {b : Bool} (hR : IsRimDrawing D L h S.r) (hF : S.FitsInside D b)

/-- **A surgered diagram agrees outside with the drawing.** -/
theorem agreeOutside_left (u : Bool) :
    AgreeOutside D (surgered hR hF u) (roundDisc 0 S.r) D.numCrossings := by
  obtain ⟨hU, hUc, hint, h₁, h₂, hf₁, hf₂, -, -⟩ := agreeOutside_surgered hR hF
  have hfit : FitsDisc D (roundDisc 0 S.r) D.numCrossings :=
    ⟨le_rfl, hR.fit, fun c _ => eq_empty_iff_forall_notMem.2 fun p hp =>
      disjoint_left.1 (hR.quad c) hp.1 (interior_subset hp.2),
      fun c hc => absurd c.isLt hc.not_gt⟩
  refine ⟨hU, hUc, hint, hR.uncoloured, fun _ => rfl, hfit, ?_,
    (outerSegments_surgered hR hF u).symm, fun c c' hc _ => ?_⟩
  · cases u
    exacts [hf₁, hf₂]
  obtain rfl : c = c' := Fin.ext hc
  obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_crossing_surgered hR hF u c
  exact ⟨e₁.symm, e₂.symm, e₃.symm, e₄.symm⟩

/-- **The surgered diagram meets the rim at ends only.** -/
theorem touchesRimAtEnds_surgered (u : Bool) :
    TouchesRimAtEnds (surgered hR hF u) (roundDisc 0 S.r) := by
  have ends : ∀ u b (e : Fin 4 ⊕ Fin 2) j,
      (tailIndex b e = (j, true) → enters b j = true) ∧
      (headIndex b u e = (j, true) → enters b j = false) := by decide
  have hout : ∀ e (he : ¬InDisc D (roundDisc 0 S.r) e),
      ¬InDisc (surgered hR hF u) (roundDisc 0 S.r) (segmentNumber D S.r (.inl ⟨e, he⟩)) ∧
      (surgered hR hF u).tail (segmentNumber D S.r (.inl ⟨e, he⟩)) = D.tail e ∧
      (surgered hR hF u).head (segmentNumber D S.r (.inl ⟨e, he⟩)) = D.head e := fun e he =>
    ⟨fun hc => absurd ((inDisc_surgered hR hF u _).1 hc) (by simp),
      by simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
        Piece.ofDiagram],
      by simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
        Piece.ofDiagram]⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (segmentNumber D S.r).surjective x
  obtain ⟨e, rfl⟩ : ∃ e, y = .inr e := by
    rcases y with y | y
    exacts [absurd ((inDisc_surgered hR hF u _).1 hx) (by simp), ⟨y, rfl⟩]
  have et : (surgered hR hF u).tail (segmentNumber D S.r (.inr e)) = S.point (tailIndex b e) := by
    simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, inside_tail]
  have eh : (surgered hR hF u).head (segmentNumber D S.r (.inr e)) =
      S.point (headIndex b u e) := by
    simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, inside_head]
  constructor
  · rw [et]
    rcases hi : tailIndex b e with ⟨j, _ | _⟩
    · exact .inl (S.corner_mem_interior j)
    obtain ⟨f, hf, hk⟩ := hF.taken j
    rw [(ends u b e j).1 hi] at hk
    exact .inr ⟨_, (hout f hf).1, (hout f hf).2.2.trans hk⟩
  · rw [eh]
    rcases hi : headIndex b u e with ⟨j, _ | _⟩
    · exact .inl (S.corner_mem_interior j)
    obtain ⟨f, hf, hk⟩ := hF.taken j
    rw [(ends u b e j).2 hi] at hk
    exact .inr ⟨_, (hout f hf).1, (hout f hf).2.1.trans hk⟩

end FloerLinks.MorseFlat.SquareInDisc

end

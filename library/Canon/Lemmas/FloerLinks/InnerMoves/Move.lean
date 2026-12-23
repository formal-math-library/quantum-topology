/-
Paths of corners inside a disc as moves.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Basic
import Canon.Lemmas.FloerLinks.InnerMoves.Coarsen
import Canon.Lemmas.FloerLinks.SameLink.Events

/-!
# Moves inside a disc along paths

A path of the corners of a cut diagram inside a disc, with placements of its ends that follow
each other, is a move of the diagram cut in the disc alone, one way and back, and the map of
points is the first placement followed by the inverse of the second.

## Main results

* `FloerLinks.InnerMoves.innerChain_of_path`: the moves.
* `FloerLinks.InnerMoves.reposition_coarse_tail`: the move starts at the cut diagram.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ} {U : Set (ℝ × ℝ)} {m : ℕ}
  {hS : IsCuts D S}

/-- The cuts are a position inside the disc. -/
theorem movesInside_tail : MovesInside D U hS (cutDiagram D S hS).tail where
  position := isPosition_tail _
  mem _ := .inr rfl
  still q _ := ⟨rfl, (cutDiagram D S hS).tail_succEdge q⟩

/-- Corners that stand still leave the diagram cut in the disc. -/
theorem reposition_coarse_tail
    (h : IsPosition (cutDiagram D _ (isCuts_innerCuts (U := U) hS))
      (coarse U hS (cutDiagram D S hS).tail)) :
    reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS))
      (coarse U hS (cutDiagram D S hS).tail) h =
      cutDiagram D _ (isCuts_innerCuts (U := U) hS) := by
  have key : ∀ (V : Fin (cutDiagram D _ (isCuts_innerCuts (U := U) hS)).numEdges → ℝ × ℝ)
      (hV : IsPosition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) V),
      V = (cutDiagram D _ (isCuts_innerCuts (U := U) hS)).tail →
      reposition _ V hV = cutDiagram D _ (isCuts_innerCuts (U := U) hS) := by
    rintro V hV rfl
    exact reposition_tail _
  refine key _ _ (funext fun (P : Fin (cutPieces D (innerCuts D U S)).card) => ?_)
  show point D (parent (pieceFrom (parent P) (start P) _ _)) (start (pieceFrom _ _ _ _)) = _
  rw [parent_pieceFrom, start_pieceFrom]
  rfl

/-- The point of a moved coarser piece lies on a finer one of the same segment, which lies on
it. -/
theorem MovesInside.exists_finer {T : Fin (cutPieces D S).card → ℝ × ℝ}
    (M : MovesInside D U hS T) (P : Fin (cutPieces D (innerCuts D U S)).card) {z : ℝ × ℝ}
    (hz : z ∈ movedSegment (cutDiagram D _ (isCuts_innerCuts hS)) (coarse U hS T) P) :
    ∃ q, z ∈ movedSegment (cutDiagram D S hS) T q ∧ ∀ (T' : Fin (cutPieces D S).card → ℝ × ℝ),
      MovesInside D U hS T' → movedSegment (cutDiagram D S hS) T' q ⊆
        movedSegment (cutDiagram D _ (isCuts_innerCuts hS)) (coarse U hS T') P := by
  rcases M.segment_cases P with ⟨he, q, hp, hs, hl, e₁, e₂⟩ | ⟨he, e₁, e₂⟩
  · refine ⟨q, ?_, fun T' M' => ?_⟩
    · unfold movedSegment at hz ⊢
      rwa [e₁, e₂] at hz
    · obtain ⟨-, q', hp', hs', -, e₁', e₂'⟩ := (M'.segment_cases P).resolve_right fun h => h.1 he
      obtain rfl : q' = q := piece_ext (hp'.trans hp.symm) (hs'.trans hs.symm)
      unfold movedSegment
      rw [e₁', e₂']
  · obtain ⟨h0, h1⟩ := innerCuts_ends hS he
    unfold movedSegment at hz
    rw [e₁, e₂, h0, h1, point_zero, point_one] at hz
    obtain ⟨y, hy, rfl⟩ := mem_segment_iff.1 hz
    obtain ⟨q, hp, hq⟩ := exists_piece hS (parent P) hy
    have hl := (hS.piece_spec q).2.2.2.2.1.le
    refine ⟨q, ?_, fun T' M' => ?_⟩
    · obtain ⟨a, b⟩ := M.still q (hp.symm ▸ he)
      unfold movedSegment
      rw [a, b, hp, segment_point hl]
      exact mem_image_of_mem _ hq
    · obtain ⟨a, b⟩ := M'.still q (hp.symm ▸ he)
      obtain ⟨-, e₁', e₂'⟩ := (M'.segment_cases P).resolve_left fun h => he h.1
      unfold movedSegment
      rw [a, b, e₁', e₂', h0, h1, hp, point_zero, point_one, segment_point hl]
      rintro _ ⟨x, hx, rfl⟩
      exact mem_segment_iff.2 ⟨x, hS.Icc_subset q hx, rfl⟩

/-- A map carrying each piece onto that of the same number makes a path a move. -/
theorem innerChain_of_image (H : IsInner D U m) {A B : Fin (cutPieces D S).card → ℝ × ℝ}
    (hA : MovesInside D U hS A) (hB : MovesInside D U hS B)
    (T : ℝ → Fin (cutPieces D S).card → ℝ × ℝ) (hcont : ContinuousOn T (Icc 0 1))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, MovesInside D U hS (T t)) (h₀ : T 0 = A) (h₁ : T 1 = B)
    (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∀ q, g '' movedSegment (cutDiagram D S hS) A q =
      movedSegment (cutDiagram D S hS) B q) :
    InnerChain U m (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS A)
        (hA.isPosition_coarse H))
      (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS B)
        (hB.isPosition_coarse H)) g := by
  subst h₀ h₁
  have hC := isCuts_innerCuts (U := U) hS
  set C := cutDiagram D _ hC with hCdef
  have hmap : ∀ {A B : Fin (cutPieces D S).card → ℝ × ℝ} (f : ℝ × ℝ → ℝ × ℝ),
      MovesInside D U hS A → MovesInside D U hS B →
      (∀ q, MapsTo f (movedSegment (cutDiagram D S hS) A q)
        (movedSegment (cutDiagram D S hS) B q)) →
      ∀ P, MapsTo f (movedSegment C (coarse U hS A) P) (movedSegment C (coarse U hS B) P) := by
    intro A B f MA MB hf P z hz
    obtain ⟨q, hq, hsub⟩ := MA.exists_finer P hz
    exact hsub B MB (hf q hq)
  have hfwd := hmap g hA hB fun q => mapsTo_iff_image_subset.2 (hg q).subset
  have hback := hmap g.symm hB hA fun q => by
    rw [← hg q]
    rintro _ ⟨x, hx, rfl⟩
    rwa [g.symm_apply_apply]
  refine InnerChain.move (D := C) (fun t => coarse U hS (T t))
    (fun t ht => (hT t ht).isPosition_coarse H) g (crossingsApart_cutDiagram H.apart)
    (continuousOn_pi.2 fun _ => (continuous_apply _).comp_continuousOn hcont)
    (fun t ht => (hA.agreeOutside H).trans ((hT t ht).agreeOutside H).symm)
    (fun t ht => (hT t ht).touchesRimAtEnds H)
    ⟨g.continuous.continuousOn, fun x hx => ⟨?_, fun c hc => ?_⟩⟩ hfwd
  · obtain ⟨P, hP⟩ := mem_iUnion.1 hx.1
    exact mem_iUnion.2 ⟨P, hfwd P hP⟩
  · refine hx.2 c ⟨?_, ?_⟩
    · exact g.symm_apply_apply x ▸ hback _ hc.1
    · exact g.symm_apply_apply x ▸ hback _ hc.2

/-- **Moves.**  A path of corners inside the disc, with placements that follow each other at its
ends, gives the moves there and back. -/
theorem innerChain_of_path (H : IsInner D U m) {A B : Fin (cutPieces D S).card → ℝ × ℝ}
    (hA : MovesInside D U hS A) (hB : MovesInside D U hS B)
    (T : ℝ → Fin (cutPieces D S).card → ℝ × ℝ) (hcont : ContinuousOn T (Icc 0 1))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, MovesInside D U hS (T t)) (h₀ : T 0 = A) (h₁ : T 1 = B)
    {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hfol : IsFollowedBy (cutDiagram D S hS) A B k k') :
    InnerChain U m (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS A)
        (hA.isPosition_coarse H))
        (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS B)
        (hB.isPosition_coarse H)) (k'.symm ∘ k) ∧
      InnerChain U m (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS B)
        (hB.isPosition_coarse H))
        (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS A)
        (hA.isPosition_coarse H)) (k.symm ∘ k') := by
  have himg : ∀ q, k.trans k'.symm '' movedSegment (cutDiagram D S hS) A q =
      movedSegment (cutDiagram D S hS) B q := fun q => by
    obtain ⟨φ, hc, hm, f₀, f₁, he⟩ := hfol q
    unfold movedSegment
    simp only [segment_eq_image_lineMap]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hc
        (show u ∈ Icc (φ 0) (φ 1) by rwa [f₀, f₁])
      exact ⟨s, hs, (k'.symm_apply_apply _).symm.trans (congrArg k'.symm (he s hs))⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨_, ⟨φ s, mapsTo_of_ends hm f₀ f₁ hs, rfl⟩, ?_⟩
      exact (congrArg k'.symm (he s hs)).symm.trans (k'.symm_apply_apply _)
  refine ⟨innerChain_of_image H hA hB T hcont hT h₀ h₁ (k.trans k'.symm) himg,
    innerChain_of_image H hB hA (fun t => T (1 - t)) ?_ (fun t ht => hT _ ?_) ?_ ?_
      (k'.trans k.symm) fun q => ?_⟩
  · exact hcont.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simpa using h₁
  · simpa using h₀
  · rw [← himg q, image_image]
    simp

end FloerLinks.InnerMoves

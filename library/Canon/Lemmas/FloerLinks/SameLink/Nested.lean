/-
Diagrams that subdivide a cut diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.CutDraws
import Canon.Lemmas.FloerLinks.SmallMove.Subdivision

/-!
# Nested diagrams

A diagram whose segments lie forwards in segments of another, with a corner at every cut and
crossing segments spanning the crossing pieces, subdivides the cut diagram.

## Main results

* `FloerLinks.SameLink.exists_isSegmentSubdivision`: the statement.
* `FloerLinks.SameLink.exists_isSegmentSubdivision_cuts`: more cuts give a subdivision.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ} {E : DrawnDiagram}

/-- A corner on a segment is an end of it. -/
theorem eq_zero_or_one_of_tail {q q' : Fin E.numEdges} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : point E q u = E.tail q') : u = 0 ∨ u = 1 := by
  rcases eq_or_ne q q' with rfl | hne
  · exact Or.inl (point_injective _ (h.trans (point_zero q).symm))
  rcases point_eq_cases hne hu (left_mem_Icc.2 zero_le_one) (h.trans (point_zero q').symm) with
    ⟨h', -⟩ | ⟨c, ⟨-, -, -, h'⟩ | ⟨-, -, -, h'⟩⟩
  · exact h'
  · linarith [(underParam_mem (D := E) c).1]
  · linarith [(overParam_mem (D := E) c).1]

/-- **Nested diagrams.**  A diagram with segments forwards in those of `D`, corners at all cuts
and the crossing pieces as crossing segments subdivides the cut diagram. -/
theorem exists_isSegmentSubdivision (hS : IsCuts D S) (a : Fin E.numEdges → Fin D.numEdges)
    (hsub : ∀ q, segment ℝ (E.tail q) (E.head q) ⊆ segment ℝ (D.tail (a q)) (D.head (a q)))
    (hfwd : ∀ q, ∃ t : ℝ, 0 < t ∧ E.head q - E.tail q = t • (D.head (a q) - D.tail (a q)))
    (hmarks : ∀ e, ∀ y ∈ S e, ∃ q, E.tail q = point D e y)
    (σ : Fin D.numCrossings ≃ Fin E.numCrossings)
    (hover : ∀ c, a (E.overEdge (σ c)) = D.overEdge c ∧
      E.tail (E.overEdge (σ c)) = point D (D.overEdge c) (start (hS.overPiece c)) ∧
      E.head (E.overEdge (σ c)) = point D (D.overEdge c) (stop (hS.overPiece c)))
    (hunder : ∀ c, a (E.underEdge (σ c)) = D.underEdge c ∧
      E.tail (E.underEdge (σ c)) = point D (D.underEdge c) (start (hS.underPiece c)) ∧
      E.head (E.underEdge (σ c)) = point D (D.underEdge c) (stop (hS.underPiece c))) :
    ∃ p, IsSegmentSubdivision (cutDiagram D S hS) E p σ := by
  have hpiece : ∀ q, ∃ (P : Fin (cutPieces D S).card) (s t : ℝ), parent P = a q ∧
      start P ≤ s ∧ s < t ∧ t ≤ stop P ∧ E.tail q = point D (a q) s ∧
      E.head q = point D (a q) t := by
    intro q
    obtain ⟨s, hs, es⟩ := mem_segment_iff.1 (hsub q (left_mem_segment ℝ _ _))
    obtain ⟨t, ht, et⟩ := mem_segment_iff.1 (hsub q (right_mem_segment ℝ _ _))
    obtain ⟨r, hr, hd⟩ := hfwd q
    have hst : s < t := by
      rw [← et, ← es, point_eq, point_eq, add_sub_add_left_eq_sub, ← sub_smul] at hd
      linarith [smul_left_injective ℝ (sub_ne_zero.2 (D.tail_ne_head _).symm) hd]
    obtain ⟨P, hP, hm⟩ := exists_piece hS (a q) (x := (s + t) / 2)
      ⟨by linarith [hs.1], by linarith [ht.2]⟩
    obtain ⟨hmem, -, -, hmem', -, -, -⟩ := hS.piece_spec P
    have hfree : ∀ y ∈ S (a q), ¬(s < y ∧ y < t) := fun y hy hsy => by
      obtain ⟨q', hq'⟩ := hmarks (a q) y hy
      have hu : (y - s) / (t - s) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have he : point E q ((y - s) / (t - s)) = E.tail q' := by
        rw [hq', point, ← es, ← et, lineMap_point, lineMap_apply_module', smul_eq_mul,
          div_mul_cancel₀ _ (by linarith : t - s ≠ 0), sub_add_cancel]
      rcases eq_zero_or_one_of_tail hu he with h | h
      · rw [div_eq_zero_iff] at h
        rcases h with h | h <;> linarith
      · rw [div_eq_one_iff_eq (by linarith : t - s ≠ 0)] at h
        linarith
    refine ⟨P, s, t, hP, not_lt.1 fun h => hfree _ (hP ▸ hmem) ⟨h, ?_⟩, hst,
      not_lt.1 fun h => hfree _ (hP ▸ hmem') ⟨?_, h⟩, es.symm, et.symm⟩
    · linarith [hm.1]
    · linarith [hm.2]
  choose p s t hp hs hst ht hes het using hpiece
  have hsI : ∀ q, s q ∈ Icc (0 : ℝ) 1 ∧ t q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨hS.Icc_subset (p q) ⟨hs q, by linarith [hst q, ht q]⟩,
      hS.Icc_subset (p q) ⟨by linarith [hst q, hs q], ht q⟩⟩
  have hmid : ∀ {q : Fin E.numEdges} {e : Fin D.numEdges} {P : Fin (cutPieces D S).card},
      a q = e → E.tail q = point D e (start P) → E.head q = point D e (stop P) →
      ∀ x ∈ Ioo (start P) (stop P), x ∈ Icc (start (p q)) (stop (p q)) := by
    intro q e P he h₁ h₂ x hx
    subst he
    rw [hes q] at h₁
    rw [het q] at h₂
    constructor
    · linarith [hs q, point_injective _ h₁, hx.1]
    · linarith [ht q, point_injective _ h₂, hx.2]
  refine ⟨p, ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun P => ?_, fun P => ?_, fun c => ?_,
    fun c => ?_⟩⟩
  · show E.tail q ∈ segment ℝ (point D (parent (p q)) (start (p q)))
      (point D (parent (p q)) (stop (p q)))
    rw [segment_point (hS.piece_spec _).2.2.2.2.1.le, hp q, hes q]
    exact mem_image_of_mem _ ⟨hs q, by linarith [hst q, ht q]⟩
  · show E.head q ∈ segment ℝ (point D (parent (p q)) (start (p q)))
      (point D (parent (p q)) (stop (p q)))
    rw [segment_point (hS.piece_spec _).2.2.2.2.1.le, hp q, het q]
    exact mem_image_of_mem _ ⟨by linarith [hst q, hs q], ht q⟩
  · have hl : 0 < stop (p q) - start (p q) := sub_pos.2 (hS.piece_spec _).2.2.2.2.1
    refine ⟨(t q - s q) / (stop (p q) - start (p q)), div_pos (by linarith [hst q]) hl, ?_⟩
    show E.head q - E.tail q = _ • (point D (parent (p q)) (stop (p q)) -
      point D (parent (p q)) (start (p q)))
    rw [hp q, hes q, het q]
    simp only [point_eq, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, div_mul_cancel₀ _ hl.ne']
  · obtain ⟨hm, h0, h1, -⟩ := hS.piece_spec P
    obtain ⟨q, hq⟩ := hmarks _ _ hm
    refine ⟨q, ?_, hq⟩
    have hlt : s q < stop (p q) := (hst q).trans_le (ht q)
    have he : point D (parent P) (start P) = point D (parent (p q)) (s q) :=
      hq.symm.trans ((hes q).trans (by rw [hp q]))
    rcases eq_or_ne (parent P) (parent (p q)) with hPq | hPq
    · have e := point_injective _ (he.trans (by rw [hPq]))
      rcases hS.eq_or_stop_eq_start hPq (left_mem_Icc.2 (hS.piece_spec P).2.2.2.2.1.le)
          (e ▸ (⟨hs q, hlt.le⟩ : s q ∈ Icc _ _)) with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact h.symm
      · linarith [(hS.piece_spec P).2.2.2.2.1]
      · linarith
    rcases point_eq_cases hPq ⟨h0, h1.le⟩ (hsI q).1 he with ⟨g, g'⟩ | ⟨c, ⟨e₁, -, e₂, -⟩ |
      ⟨e₁, -, e₂, -⟩⟩
    · rw [g.resolve_right h1.ne, g'.resolve_right (by linarith [hst q, (hsI q).2.2]), point_zero,
        point_zero] at he
      exact absurd (tail_injective D he) hPq
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.over_notMem c)
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.under_notMem c)
  · obtain ⟨-, h0, -, hm, hl, h1, -⟩ := hS.piece_spec P
    obtain ⟨q', hq'⟩ := hmarks _ _ (hS.piece_spec (hS.nextPiece P)).1
    obtain ⟨q, hq, -⟩ := E.existsUnique_prev q'
    rw [hq', hS.point_start_nextPiece P] at hq
    refine ⟨q, ?_, hq⟩
    have hlt : start (p q) < t q := (hs q).trans_lt (hst q)
    have he : point D (parent P) (stop P) = point D (parent (p q)) (t q) :=
      hq.symm.trans ((het q).trans (by rw [hp q]))
    rcases eq_or_ne (parent P) (parent (p q)) with hPq | hPq
    · have e := point_injective _ (he.trans (by rw [hPq]))
      rcases hS.eq_or_stop_eq_start hPq (right_mem_Icc.2 hl.le)
          (e ▸ (⟨hlt.le, ht q⟩ : t q ∈ Icc _ _)) with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact h.symm
      · linarith
      · linarith
    rcases point_eq_cases hPq ⟨h0.trans hl.le, h1⟩ (hsI q).2 he with ⟨g, g'⟩ |
      ⟨c, ⟨e₁, -, e₂, -⟩ | ⟨e₁, -, e₂, -⟩⟩
    · rw [g.resolve_left (by linarith), g'.resolve_left (by linarith [hst q, (hsI q).1.1]),
        point_one, point_one] at he
      exact absurd (D.head_injective he) hPq
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.over_notMem c)
    · exact absurd (e₁ ▸ e₂ ▸ hm) (hS.under_notMem c)
  · obtain ⟨e, h₁, h₂⟩ := hover c
    refine ⟨hS.eq_overPiece ((hp _).trans e) (hmid e h₁ h₂ _ (hS.overParam_mem_Ioo c)),
      h₁.trans ?_, h₂.trans ?_⟩
    · exact congrArg (point D · _) (hS.parent_overPiece c).symm
    · exact congrArg (point D · _) (hS.parent_overPiece c).symm
  · obtain ⟨e, h₁, h₂⟩ := hunder c
    refine ⟨hS.eq_underPiece ((hp _).trans e) (hmid e h₁ h₂ _ (hS.underParam_mem_Ioo c)),
      h₁.trans ?_, h₂.trans ?_⟩
    · exact congrArg (point D · _) (hS.parent_underPiece c).symm
    · exact congrArg (point D · _) (hS.parent_underPiece c).symm

/-- **More cuts.**  Cuts that leave the crossing pieces as they are subdivide. -/
theorem exists_isSegmentSubdivision_cuts {S' : Fin D.numEdges → Finset ℝ} (hS : IsCuts D S)
    (hS' : IsCuts D S') (hsub : ∀ e, S e ⊆ S' e)
    (hover : ∀ c, start (hS'.overPiece c) = start (hS.overPiece c) ∧
      stop (hS'.overPiece c) = stop (hS.overPiece c))
    (hunder : ∀ c, start (hS'.underPiece c) = start (hS.underPiece c) ∧
      stop (hS'.underPiece c) = stop (hS.underPiece c)) :
    ∃ P, IsSegmentSubdivision (cutDiagram D S hS) (cutDiagram D S' hS') P
      (Equiv.refl _) :=
  exists_isSegmentSubdivision (E := cutDiagram D S' hS') hS parent
    (fun q => by
      show segment ℝ (point D (parent q) (start q)) (point D (parent q) (stop q)) ⊆ _
      rw [segment_point (hS'.piece_spec q).2.2.2.2.1.le]
      rintro z ⟨y, hy, rfl⟩
      exact mem_segment_iff.2 ⟨y, hS'.Icc_subset q hy, rfl⟩)
    (fun q => ⟨stop q - start q, sub_pos.2 (hS'.piece_spec q).2.2.2.2.1, by
      show point D (parent q) (stop q) - point D (parent q) (start q) = _
      rw [point_eq, point_eq, add_sub_add_left_eq_sub, ← sub_smul]⟩)
    (fun e y hy => by
      by_cases h : y = 1
      · refine ⟨pieceFrom (D.succEdge e) 0 (hS'.zero_mem _) zero_ne_one, ?_⟩
        show point D (parent _) (start _) = _
        rw [parent_pieceFrom, start_pieceFrom, h, point_zero, point_one, D.tail_succEdge]
      · refine ⟨pieceFrom e y (hsub e hy) h, ?_⟩
        show point D (parent _) (start _) = _
        rw [parent_pieceFrom, start_pieceFrom])
    (Equiv.refl _)
    (fun c => by
      refine ⟨hS'.parent_overPiece c, ?_, ?_⟩
      · show point D (parent (hS'.overPiece c)) (start (hS'.overPiece c)) = _
        rw [hS'.parent_overPiece, (hover c).1]
      · show point D (parent (hS'.overPiece c)) (stop (hS'.overPiece c)) = _
        rw [hS'.parent_overPiece, (hover c).2])
    fun c => by
      refine ⟨hS'.parent_underPiece c, ?_, ?_⟩
      · show point D (parent (hS'.underPiece c)) (start (hS'.underPiece c)) = _
        rw [hS'.parent_underPiece, (hunder c).1]
      · show point D (parent (hS'.underPiece c)) (stop (hS'.underPiece c)) = _
        rw [hS'.parent_underPiece, (hunder c).2]

end FloerLinks.SameLink

/-
Slides across a square make no large face.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlideMap

/-!
# Slides across a square

An edge is slid over a circle through a square, and the face beyond the edge is marked.  The square
becomes two bigons, the strip between the circle and its parallel consists of squares, and the other
unmarked faces keep their size.  So the slid map is nice when the old one is.

## Main results

* `FurtherProofs.BorderedSlides.half_slid_le`: if the unmarked faces are bigons and squares
  before the slide, they are bigons and squares after it.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart}

/-- A face with a dart whose two edges have the same ends is a bigon. -/
theorem half_eq_one {x : M.Dart} (h : M.sB x = M.sA x) : M.half x = 1 :=
  minimalPeriod_eq_one_iff_isFixedPt.2 (show M.sB (M.sA x) = x by rw [← h, M.sB_sB])

/-- The two parts of a square after a slide across it are bigons. -/
theorem half_slid_part (h : (bare M).CanSlide t e) (he : e = M.sA (M.sB t)) (ht : M.half t ≤ 2)
    {x : M.Dart} (hx : M.SameFace t x) : (slid h).half (slideOld t e x) = 1 := by
  have hside : e ∈ M.side e := self_mem_side e
  have ht₀ : t ∉ M.side e := h.notMem_side (true, false)
  have ht₁ : M.sB t ∉ M.side e := h.notMem_side (false, false)
  have h2 : M.half t = 2 := by
    refine ht.antisymm (not_lt.1 fun h1 => ht₀ ?_)
    have h3 := rot_iterate_half (M := M) t
    have h4 := half_pos (M := M) t
    rw [show M.half t = 1 by omega, iterate_one, rot] at h3
    have h5 : M.sB t = M.sA t := by rw [← h3, M.sB_sB, h3]
    simpa [he, h5] using hside
  have hA : M.sA t = M.sB e := by rw [he, sA_sB_comm h2, M.sB_sB]
  -- the two bigons
  have hT : (slid h).sB (slideOld t e t) = (slid h).sA (slideOld t e t) := by
    refine Eq.trans ?_ (slid_sA_old h t).symm
    rw [hA, slideOld_of_mem ((sB_mem_side e).2 hside)]
    exact (congrArg _ (slideOld_of_notMem ht₀)).trans (slide_sB_betaEnd h true false)
  have hE : (slid h).sB (slideOld t e (M.sB t)) = (slid h).sA (slideOld t e (M.sB t)) := by
    refine Eq.trans ?_ (slid_sA_old h _).symm
    rw [← he, slideOld_of_mem hside]
    exact (congrArg _ (slideOld_of_notMem ht₁)).trans (slide_sB_betaEnd h false false)
  have hsA : ∀ y, (slid h).half (slideOld t e (M.sA y)) = (slid h).half (slideOld t e y) :=
    fun y => (congrArg _ (slid_sA_old h y)).symm.trans (half_sA _)
  have hx' : x ∈ ({t, M.sA t, M.sB t, M.sA (M.sB t)} : Set M.Dart) := by
    have hc := sA_sB_comm h2
    refine hx.mem_of_closed ?_ (.inl rfl)
    rintro y (rfl | rfl | rfl | rfl)
    exacts [⟨.inr (.inl rfl), .inr (.inr (.inl rfl))⟩,
      ⟨.inl (M.sA_sA _), .inr (.inr (.inr hc.symm))⟩,
      ⟨.inr (.inr (.inr rfl)), .inl (M.sB_sB _)⟩,
      ⟨.inr (.inr (.inl (M.sA_sA _))), .inr (.inl (by rw [hc, M.sB_sB]))⟩]
  rcases hx' with rfl | rfl | rfl | rfl
  exacts [half_eq_one hT, (hsA _).trans (half_eq_one hT), half_eq_one hE,
    (hsA _).trans (half_eq_one hE)]

/-- **A slide across a square makes no large face.** -/
theorem half_slid_le (h : (bare M).CanSlide t e) (he : e = M.sA (M.sB t))
    (hB : M.marked (M.fB t)) (hM : ∀ x, ¬ M.marked x → M.half x ≤ 2) {X : (slid h).Dart}
    (hX : ¬ (slid h).marked X) : (slid h).half X ≤ 2 := by
  have hold : ∀ x, ¬ M.marked x → (slid h).half (slideOld t e x) ≤ 2 := by
    intro x hx
    by_cases htx : M.SameFace t x
    · exact (half_slid_part h he (hM t fun hm => hx (htx.marked_iff.1 hm)) htx).trans_le one_le_two
    · subst he
      refine (half_kept_le (M := bare M) (t := t) (j := 0) h (x := x) fun y hy =>
        ⟨?_, fun hty => htx (SameFace.trans hty (SameFace.symm hy))⟩).trans (hM x hx)
      rintro ⟨⟨b, _ | _⟩, rfl⟩
      · exact htx (SameFace.trans (sameFace_betaEnd b false) (SameFace.symm hy))
      · refine hx ((SameFace.marked_iff (M := M) hy).2 ?_)
        cases b
        exacts [by simpa [betaEnd, ← M.sB_fB] using hB, hB]
  have hnew : ∀ x ∈ M.side e, ¬ (slid h).marked (.inl x) → (slid h).half (.inl x) ≤ 2 := by
    intro x hx hm
    subst he
    exact half_slide_strip_le (M := bare M) (t := t) (j := 0) h hx
      (fun hc => hm (.inr ⟨.inl hc, hB⟩)) fun hc => hm (.inr ⟨.inr hc, hB⟩)
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · by_cases hx : x ∈ M.side e
    · exact hnew x hx hX
    · have h1 := slideOld_of_notMem (t := t) hx
      exact h1 ▸ hold x fun hm => hX (.inl ⟨hx, hm⟩)
  · exact slideOld_of_mem (t := t) hx ▸ hold x hX
  · have h1 : (slid h).sA (.inl x) = .inr (⟨x, hx⟩, true) := slide_sA_inl h hx
    rw [← h1] at hX ⊢
    exact (half_sA _).trans_le (hnew x hx (mt ((slid h).marked_sA _).2 hX))

end FurtherProofs.BorderedSlides

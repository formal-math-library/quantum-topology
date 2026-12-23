/-
The map after a slide over a circle that meets marked faces.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Band

/-!
# Slides over circles that meet marked faces

`SquareMap.slide` asks that no face along the circle slid over is marked.  Without that condition
the darts and the four involutions stay the same.  The thin squares between the circle and its
parallel are unmarked, the gap between them takes the marking of the face beyond the edge that is
slid, and the other faces keep theirs.

## Main definitions

* `FurtherProofs.BorderedSlides.bare`: the map with no face marked.
* `FurtherProofs.BorderedSlides.slid`: the map after the slide.

## Main results

* `FurtherProofs.BorderedSlides.slid_marked_old`: the old faces keep their marking.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- The map with no face marked. -/
@[reducible]
def bare (M : SquareMap) : SquareMap :=
  { M with
    marked := fun _ => False
    marked_sA := fun _ => Iff.rfl
    marked_sB := fun _ => Iff.rfl }

variable {M : SquareMap} {t e : M.Dart}

/-- The marking after a slide: the gap is marked like the face beyond the edge of `t`. -/
def slidMarked (t e : M.Dart) : SlideDart t e → Prop
  | .inl x => (x ∉ M.side e ∧ M.marked x) ∨ (x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)
  | .inr (x, true) => ((x : M.Dart) = e ∨ (x : M.Dart) = M.sB e) ∧ M.marked (M.fB t)
  | .inr (x, false) => M.marked x

theorem slidMarked_sA (X : SlideDart t e) : slidMarked t e (slideSA t e X) ↔ slidMarked t e X := by
  have he := self_mem_side (M := M) e
  have he' := (sB_mem_side (M := M) e).2 he
  have hne : ∀ {y}, y ∉ M.side e → ¬ (y = e ∨ y = M.sB e) := by
    rintro y hy (rfl | rfl) <;> contradiction
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · by_cases hx : x ∈ M.side e
    · simp [slideSA, hx, slidMarked]
    · by_cases hx' : M.sA x ∈ M.side e
      · simp [slideSA, hx, hx', slidMarked, hne hx]
      · simp [slideSA, hx, hx', slidMarked, hne hx, hne hx']
  · by_cases hx' : M.sA x ∈ M.side e
    · simp [slideSA, hx', slidMarked]
    · simp [slideSA, hx', slidMarked, hne hx']
  · simp [slideSA, slidMarked, hx]

theorem slidMarked_sB (h : (bare M).CanSlide t e) (X : SlideDart t e) :
    slidMarked t e (slideSB t e X) ↔ slidMarked t e X := by
  have he := self_mem_side (M := M) e
  have he' := (sB_mem_side (M := M) e).2 he
  have hne : ∀ {y}, y ∉ M.side e → ¬ (y = e ∨ y = M.sB e) := by
    rintro y hy (rfl | rfl) <;> contradiction
  have hend : ∀ p, betaEnd t p ∉ M.side e := h.notMem_side
  have hte : M.marked e ↔ M.marked t := (SameFace.marked_iff (M := M) h.sameFace).symm
  have hkey : ∀ b k, slidMarked t e (.inl (betaEnd t (b, k))) ↔
      slidMarked t e (.inr (slideEnd e b, k)) := by
    intro b k
    have h₁ := hend (b, k)
    have h₂ := hne h₁
    cases b <;> cases k <;> simp [slidMarked, h₁, h₂, slideEnd, hte]
    all_goals simp [betaEnd, ← M.sB_fB]
  rcases X with x | ⟨⟨x, hx⟩, k⟩
  · by_cases hx : ∃ p, betaEnd t p = x
    · obtain ⟨⟨b, k⟩, rfl⟩ := hx
      rw [slideSB, (betaEnd_injective t).extend_apply]
      exact (hkey b k).symm
    · have h₃ : M.sB x = e ↔ x = M.sB e := ⟨fun hc => by simp [← hc], fun hc => by simp [hc]⟩
      simp [slideSB, extend_apply' _ _ _ hx, slidMarked, M.sB_injective.eq_iff, sB_mem_side, h₃,
        or_comm]
  · by_cases h₁ : x = e
    · subst h₁
      simpa [slideSB, slideEnd] using hkey false k
    by_cases h₂ : x = M.sB e
    · subst h₂
      simpa [slideSB, slideEnd, M.sB_ne_self] using hkey true k
    · have h₃ : M.sB x ≠ e := fun hc => h₂ (by simp [← hc])
      have h₄ : M.sB x ≠ M.sB e := fun hc => h₁ (M.sB_injective hc)
      cases k <;> simp [slideSB, h₁, h₂, h₃, h₄, slidMarked]

/-- The map after the edge of `t` is slid over the circle with the side `M.side e`. -/
def slid (h : (bare M).CanSlide t e) : SquareMap :=
  { (bare M).slide t e h with
    marked := slidMarked t e
    marked_sA := by
      rintro (x | ⟨x, _ | _⟩)
      exacts [slidMarked_sA (M := M) (.inl x), slidMarked_sA (M := M) (.inr (x, false)),
        slidMarked_sA (M := M) (.inr (x, true))]
    marked_sB := by
      rintro (x | x)
      exacts [slidMarked_sB h (.inl x), slidMarked_sB h (.inr x)] }

section Values

variable (h : (bare M).CanSlide t e)

theorem slid_sA_old (x : M.Dart) :
    (slid h).sA (slideOld t e x) = slideOld t e (M.sA x) :=
  slide_sA_old h x

theorem slid_sB_old {x : M.Dart} (hx : ¬ ∃ q, betaEnd t q = x) (h₁ : x ≠ e) (h₂ : x ≠ M.sB e) :
    (slid h).sB (slideOld t e x) = slideOld t e (M.sB x) :=
  slide_sB_old h hx h₁ h₂

theorem slid_marked_old (x : M.Dart) : (slid h).marked (slideOld t e x) ↔ M.marked x := by
  by_cases hx : x ∈ M.side e
  · rw [slideOld_of_mem hx]
    exact Iff.rfl
  · have h₁ : ¬ (x = e ∨ x = M.sB e) := by
      rintro (rfl | rfl)
      exacts [hx (self_mem_side _), hx ((sB_mem_side _).2 (self_mem_side _))]
    rw [slideOld_of_notMem hx]
    simp [slid, slidMarked, hx, h₁]

end Values

end FurtherProofs.BorderedSlides

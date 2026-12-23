/-
Double fingers between two beta circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Fronts

/-!
# Double fingers

The outer edge of a tracked square between two circles is pushed across an alpha edge, and the inner
edge after it.  At the tip there is a new front.

## Main definitions

* `FurtherProofs.BorderedSlides.CanDouble`: the conditions.
* `FurtherProofs.BorderedSlides.CanDouble.tracking`: the tracked faces after the double finger.

## Main results

* `FurtherProofs.BorderedSlides.CanDouble.isFront`: the new front.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push

variable {M : SquareMap}

/-- The edge of `s`, behind a tracked square, can be pushed across the alpha edge of `c`, and the
opposite edge of the square after it. -/
structure CanDouble (T : Tracking M) (b : Bool) (s c : M.Dart) : Prop where
  /-- The square is tracked. -/
  inside : T.inside (M.fB s)
  /-- The outer edge. -/
  along : T.along b (M.fB s)
  /-- The inner edge. -/
  along_sA : T.along (!b) (M.sA (M.fB s))
  /-- It is a square. -/
  half_eq : M.half (M.fB s) = 2
  /-- The face before it is unmarked. -/
  not_marked : ¬ M.marked s
  /-- The alpha edge is on this face. -/
  sameFace : M.SameFace s c
  /-- The orientation of the crossed edge. -/
  parity_eq : M.parity c = !M.parity s
  /-- The crossed edge begins at the outer circle. -/
  along_fB : T.along b (M.fB c)

namespace CanDouble

variable {T : Tracking M} {b : Bool} {s c x : M.Dart} (h : CanDouble T b s c)
include h

/-- The face before the square is not tracked. -/
theorem not_inside : ¬ T.inside s := fun hs => Tracking.not_inside_fB hs h.inside

/-- The faces on both sides of the crossed edge are not tracked. -/
theorem not_inside_alphaEnd (e f : Bool) :
    ¬ T.inside (alphaEnd (fun _ : Fin 1 => c) (0, e, f)) := fun hx => by
  have hc : ¬ T.inside c := fun h' => h.not_inside ((T.inside_iff h.sameFace).2 h')
  cases f
  · exact hc ((T.inside_iff (sameFace_near e)).2 hx)
  · have := T.beyond _ ((T.inside_iff (sameFace_beyond e)).2 hx)
    rw [M.fA_fA] at this
    exact this.elim hc fun hm => h.not_marked (h.sameFace.marked_iff.2 hm)

/-- The alpha edges of tracked faces are not crossed. -/
theorem not_alphaEnd_of_inside (hx : T.inside x) :
    ¬ ∃ q, alphaEnd (fun _ : Fin 1 => c) q = x := by
  rintro ⟨⟨i, e, f⟩, rfl⟩
  obtain rfl := Fin.fin_one_eq_zero i
  exact h.not_inside_alphaEnd e f hx

/-- Alpha edges behind the other circle are not crossed. -/
theorem not_alphaEnd_of_along (hx : T.along (!b) (M.fB x)) (hx' : T.along (!b) (M.fB (M.sA x))) :
    ¬ ∃ q, alphaEnd (fun _ : Fin 1 => c) q = x := by
  have key : ∀ {y}, T.along (!b) (M.fB y) → y ≠ c ∧ y ≠ M.fA c := fun {y} hy => by
    constructor <;> rintro rfl
    · exact Tracking.not_along_not h.along_fB hy
    · rw [← M.fA_fB, T.along_fA] at hy
      exact Tracking.not_along_not h.along_fB hy
  rintro ⟨⟨i, _ | _, _ | _⟩, rfl⟩
  · exact (key hx).1 rfl
  · exact (key hx).2 rfl
  · exact (key hx').1 (by simp [alphaEnd])
  · exact (key hx').2 (by simp [alphaEnd, M.sA_fA])

/-- Edges along or behind the other circle are not the outer one. -/
theorem not_betaEnd (hx : T.along (!b) x ∨ T.along (!b) (M.fB x)) :
    ¬ ∃ q, betaEnd s q = x := by
  rintro ⟨⟨e, _ | _⟩, rfl⟩
  · have key : T.along b (M.fB (betaEnd s (e, false))) := by
      cases e <;> simp [betaEnd, ← M.sB_fB, T.along_sB, h.along]
    exact hx.elim (fun hx => Tracking.not_along_fB hx key) (Tracking.not_along_not key)
  · have key : T.along b (betaEnd s (e, true)) := by
      cases e <;> simp [betaEnd, ← M.sB_fB, T.along_sB, h.along]
    exact hx.elim (Tracking.not_along_not key) (Tracking.not_along_fB key)

/-- The outer edge can be pushed. -/
theorem canPush : M.CanPush s fun _ : Fin 1 => c where
  parity_eq _ := h.parity_eq
  separated i j hij := absurd (Fin.ext (by omega)) hij
  not_marked := h.not_marked
  not_marked_near _ hm := h.not_marked (h.sameFace.marked_iff.2 hm)
  not_marked_far i := i.elim0

/-- The inner edge and the mouth of the first finger are on one face. -/
theorem sameFace_inner : (poked h.canPush).SameFace (.inl (M.sA (M.fB s)))
    (.inr (0, false, false, true)) := by
  have h1 : (poked h.canPush).sA (.inl (M.fB s)) = .inl (M.sA (M.fB s)) :=
    push_sA_inl h.canPush (h.not_alphaEnd_of_inside h.inside)
  have h2 : (poked h.canPush).sB (.inl (M.fB s)) = .inr (0, true, false, true) :=
    push_sB_betaEnd h.canPush true true
  exact (h1 ▸ sameFace_sA _).symm.trans ((h2 ▸ sameFace_sB _).trans (sameFace_sA _))

/-- The inner edge can be pushed after the outer one. -/
theorem canPush_inner : (poked h.canPush).CanPush (.inl (M.sA (M.fB s)))
    fun _ : Fin 1 => .inr (0, false, false, true) where
  parity_eq _ := by
    show xor (xor (xor (M.parity s) false) false) true = !M.parity (M.sA (M.fB s))
    simp
  separated i j hij := absurd (Fin.ext (by omega)) hij
  not_marked := T.not_marked _ ((T.inside_sA _).2 h.inside)
  not_marked_near _ hm := T.not_marked _ h.inside hm.2
  not_marked_far i := i.elim0

/-- The tracked faces after the double finger. -/
def tracking : Tracking (poked h.canPush_inner) :=
  (T.poke h.canPush h.sameFace).poke h.canPush_inner h.sameFace_inner

/-- The old darts keep their sides. -/
theorem along_inl {b' : Bool} : h.tracking.along b' (.inl (.inl x)) ↔ T.along b' x := by
  cases b' <;> rfl

/-- Other alpha edges stay. -/
theorem sA_inl (hx : ¬ ∃ q, alphaEnd (fun _ : Fin 1 => c) q = x) :
    (poked h.canPush_inner).sA (.inl (.inl x)) = .inl (.inl (M.sA x)) := by
  refine (push_sA_inl h.canPush_inner ?_).trans (congrArg Sum.inl (push_sA_inl h.canPush hx))
  rintro ⟨⟨i, _ | _, _ | _⟩, hq⟩ <;> exact Sum.inr_ne_inl hq

/-- The ends of the inner edge after the first finger. -/
theorem betaEnd_inner (q : Bool × Bool) :
    betaEnd (M := poked h.canPush) (.inl (M.sA (M.fB s))) q =
      .inl (betaEnd (M.sA (M.fB s)) q) := by
  have h1 : (poked h.canPush).sB (.inl (M.sA (M.fB s))) = .inl (M.sB (M.sA (M.fB s))) :=
    push_sB_inl h.canPush (h.not_betaEnd (.inl h.along_sA))
  obtain ⟨_ | _, _ | _⟩ := q
  exacts [h1, congrArg (poked h.canPush).fB h1, rfl, rfl]

/-- Other beta edges stay. -/
theorem sB_inl (hx : ¬ ∃ q, betaEnd s q = x) (hx' : ¬ ∃ q, betaEnd (M.sA (M.fB s)) q = x) :
    (poked h.canPush_inner).sB (.inl (.inl x)) = .inl (.inl (M.sB x)) := by
  refine (push_sB_inl h.canPush_inner ?_).trans (congrArg Sum.inl (push_sB_inl h.canPush hx))
  rintro ⟨q, hq⟩
  exact hx' ⟨q, Sum.inl_injective ((h.betaEnd_inner q).symm.trans hq)⟩

/-- The dart before the tip of the double finger. -/
abbrev tip : (poked h.canPush_inner).Dart := .inl (.inr (0, true, true, false))

/-- Along the inner side of the tip. -/
theorem sA_fB_tip : (poked h.canPush_inner).sA (.inl (.inr (0, true, true, true))) =
    .inr (0, true, true, false) :=
  push_sA_alphaEnd h.canPush_inner 0 true true

/-- The next edge before the tip. -/
theorem sA_sB_tip : (poked h.canPush_inner).sA ((poked h.canPush_inner).sB h.tip) =
    .inl (.inl (M.fA c)) := by
  have h1 : (poked h.canPush_inner).sB h.tip = .inl (.inr (0, false, true, false)) := by
    refine (push_sB_inl h.canPush_inner ?_).trans
      (congrArg Sum.inl (sB_tipDart h.canPush true false))
    rintro ⟨q, hq⟩
    exact Sum.inl_ne_inr ((h.betaEnd_inner q).symm.trans hq)
  rw [h1]
  refine push_sA_inl h.canPush_inner ?_
  rintro ⟨⟨i, _ | _, _ | _⟩, hq⟩ <;> simpa using congrArg (fun z => z.2.2.2) (Sum.inr_injective hq)

/-- The face before the tip. -/
theorem sameFace_tip (y : (poked h.canPush_inner).Dart) :
    (poked h.canPush_inner).SameFace y h.tip ↔
      (poked h.canPush_inner).SameFace y (.inl (.inl (M.fA c))) := by
  rw [← h.sA_sB_tip, sameFace_sA_right, sameFace_sB_right]

/-- The bigon behind the tip. -/
theorem innerEnd_tip : innerEnd (poked h.canPush_inner) h.tip = .inr (0, false, true, true) := by
  show (poked h.canPush_inner).sB ((poked h.canPush_inner).fB
    ((poked h.canPush_inner).sA (.inl (.inr (0, true, true, true))))) = _
  rw [h.sA_fB_tip]
  exact sB_tipDart h.canPush_inner true true

/-- The tip is seen with the same orientation. -/
theorem parity_tip : (poked h.canPush_inner).parity h.tip = M.parity s := by
  show xor (xor (xor (M.parity s) true) true) false = M.parity s
  simp

/-- **At the tip there is a new front.** -/
theorem isFront : IsFront h.tracking b h.tip where
  inside := h.inside
  along := by
    have := h.along
    cases b <;> exact this
  along_sA := by
    have := h.along_sA
    show h.tracking.along _ ((poked h.canPush_inner).sA (.inl (.inr (0, true, true, true))))
    rw [h.sA_fB_tip]
    cases b <;> exact this
  not_marked hm := by
    change (poked h.canPush_inner).marked ((poked h.canPush_inner).fB
      ((poked h.canPush_inner).sA (.inl (.inr (0, true, true, true))))) at hm
    rw [h.sA_fB_tip] at hm
    exact hm
  half_le := by
    show (poked h.canPush_inner).half ((poked h.canPush_inner).fB
      ((poked h.canPush_inner).sA (.inl (.inr (0, true, true, true))))) ≤ 1
    rw [h.sA_fB_tip]
    exact half_tipDart_inner h.canPush_inner true
  along_next := by
    rw [h.sA_sB_tip]
    refine h.along_inl.2 ?_
    rw [← M.fA_fB, T.along_fA]
    exact h.along_fB

/-- Edges seen from behind stay, except for the two edges of the square. -/
theorem sB_inl_of_along {b' : Bool} (hx : T.along b' (M.fB x)) (h1 : x ≠ s) (h2 : x ≠ M.sB s)
    (h3 : x ≠ innerEnd M s) (h4 : x ≠ M.sB (innerEnd M s)) :
    (poked h.canPush_inner).sB (.inl (.inl x)) = .inl (.inl (M.sB x)) := by
  refine h.sB_inl ?_ ?_
  · rintro ⟨⟨_ | _, _ | _⟩, rfl⟩
    · exact h2 rfl
    · refine Tracking.not_along_fB h.along (b' := b') ?_
      simpa [betaEnd, T.along_sB] using hx
    · exact h1 rfl
    · exact Tracking.not_along_fB h.along hx
  · rintro ⟨⟨_ | _, _ | _⟩, rfl⟩
    · refine Tracking.not_along_fB h.along_sA (b' := b') ?_
      simpa [betaEnd, ← M.sB_fB, T.along_sB] using hx
    · exact h3 (M.sB_fB _).symm
    · exact Tracking.not_along_fB h.along_sA hx
    · exact h4 (M.sB_sB _).symm

/-- Ways along the sides stay, off the two edges of the square. -/
theorem leads {b' : Bool} {F : Set M.Dart} {F' : Set (poked h.canPush_inner).Dart}
    (hF : ∀ {y}, T.along b' (M.fB y) → y ∉ F →
      y ≠ s ∧ y ≠ innerEnd M s ∧ .inl (.inl y) ∉ F') {n : ℕ}
    (hx : T.along b' (M.fB x)) (hp : M.parity x = M.parity s) (hl : Leads F n x) :
    Leads (M := poked h.canPush_inner) F' n (.inl (.inl x)) := by
  induction n generalizing x with
  | zero => exact hl
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := hF hx hl.1
    refine ⟨h3, ?_⟩
    rw [h.sB_inl_of_along hx h1 (M.ne_of_parity (by simp [hp])) h2
      (M.ne_of_parity (by simp [hp, innerEnd]))]
    refine ih ?_ ?_ hl.2
    · rwa [← M.fA_fB, T.along_fA, ← M.sB_fB, T.along_sB]
    · simpa using hp

section Other

variable {z : M.Dart} (hz : IsFront T (!b) z) (hp : M.parity z = M.parity s)
  (h1 : s ≠ innerEnd M z) (h2 : z ≠ innerEnd M s) (h3 : M.fA c ≠ innerEnd M z)

include hz in
/-- The inner edge of another front stays. -/
theorem sA_inl_other : (poked h.canPush_inner).sA (.inl (.inl (M.fB z))) =
    .inl (.inl (M.sA (M.fB z))) :=
  h.sA_inl (h.not_alphaEnd_of_inside hz.inside)

include hz hp h1 in
/-- The bigon behind another front keeps its ends. -/
theorem innerEnd_inl : innerEnd (poked h.canPush_inner) (.inl (.inl z)) =
    .inl (.inl (innerEnd M z)) := by
  have hb : T.along b (M.fB (M.fB (M.sA (M.fB z)))) := by simpa using hz.along_sA
  have hb' : ∀ y, T.along (!b) (M.fB y) → M.fB (M.sA (M.fB z)) ≠ y := fun y hy e =>
    Tracking.not_along_not hb (e ▸ hy)
  show (poked h.canPush_inner).sB ((poked h.canPush_inner).fB
    ((poked h.canPush_inner).sA (.inl (.inl (M.fB z))))) = _
  rw [h.sA_inl_other hz]
  refine h.sB_inl_of_along hb (M.ne_of_parity (by simp [hp])) (fun e => h1 ?_)
    (hb' _ (Tracking.along_fB_innerEnd h.along_sA)) (hb' _ ?_)
  · rw [innerEnd, e, M.sB_sB]
  · rw [← M.sB_fB, T.along_sB]
    exact Tracking.along_fB_innerEnd h.along_sA

include hz hp h2 in
/-- The next edge before another front stays. -/
theorem sA_sB_inl_other : (poked h.canPush_inner).sA ((poked h.canPush_inner).sB (.inl (.inl z))) =
    .inl (.inl (M.sA (M.sB z))) := by
  have hb : ∀ y, T.along b (M.fB y) → z ≠ y := fun y hy e =>
    Tracking.not_along_not hy (e ▸ hz.along)
  rw [h.sB_inl_of_along hz.along (hb s h.along) (hb _ ?_) h2
    (M.ne_of_parity (by simp [hp, innerEnd]))]
  · refine h.sA_inl (h.not_alphaEnd_of_along ?_ hz.along_next)
    rw [← M.sB_fB, T.along_sB]
    exact hz.along
  · rw [← M.sB_fB, T.along_sB]
    exact h.along

include hz hp h1 h3 in
/-- The bigon behind another front stays. -/
theorem half_behind_le :
    (poked h.canPush_inner).half (.inl (.inl (M.fB (M.sA (M.fB z))))) ≤ 1 := by
  have hv : ¬ T.inside (M.fB (M.sA (M.fB z))) :=
    Tracking.not_inside_fB ((T.inside_sA _).2 hz.inside)
  have hle : (poked h.canPush).half (.inl (M.fB (M.sA (M.fB z)))) ≤ 1 := by
    refine (half_inl_le (k₁ := 0) (k₂ := 0) h.canPush h.sameFace (fun hs => ?_) (fun hs => ?_)
      fun hs => absurd ((T.inside_iff hs).2 h.inside) hv).trans hz.half_le
    · rcases hz.eq_or_eq hs.symm with e | e
      · exact absurd e (M.ne_of_parity (by simp [hp]))
      · exact absurd e h1
    · rcases hz.eq_or_eq hs with e | e
      · exact absurd e (M.ne_of_parity (by simp [hp, h.parity_eq]))
      · exact absurd e h3
  refine (half_inl_le (k₁ := 0) (k₂ := 0) h.canPush_inner h.sameFace_inner (fun hs => ?_)
    (fun hs => ?_) fun hs => ?_).trans hle
  · exact hv ((T.inside_iff (sameFace_of_inl h.canPush h.sameFace hs)).1
      ((T.inside_sA _).2 h.inside))
  · exact absurd hs.symm (not_sameFace_tipDart_inner h.canPush false _)
  · have hb : T.along b (M.fB (innerEnd M z)) := by
      simpa using Tracking.along_fB_innerEnd hz.along_sA
    have hb' : T.along b (M.fB (M.fB (M.sA (M.fB z)))) := by simpa using hz.along_sA
    have hs' : T.along (!b) (M.fB (M.fB (M.sA (M.fB s)))) := by simpa using h.along_sA
    rcases hz.eq_or_eq (sameFace_of_inl h.canPush h.sameFace hs) with e | e
    · exact absurd hs' (Tracking.not_along_not (e ▸ hb'))
    · exact absurd hs' (Tracking.not_along_not (e ▸ hb))

include hz hp h1 h2 h3 in
/-- **Another front stays.** -/
theorem isFront_inl : IsFront h.tracking (!b) (.inl (.inl z)) where
  inside := hz.inside
  along := h.along_inl.2 hz.along
  along_sA := by
    show h.tracking.along _ ((poked h.canPush_inner).sA (.inl (.inl (M.fB z))))
    rw [h.sA_inl_other hz]
    exact h.along_inl.2 hz.along_sA
  not_marked := by
    show ¬ (poked h.canPush_inner).marked ((poked h.canPush_inner).fB
      ((poked h.canPush_inner).sA (.inl (.inl (M.fB z)))))
    rw [h.sA_inl_other hz]
    exact hz.not_marked
  half_le := by
    show (poked h.canPush_inner).half ((poked h.canPush_inner).fB
      ((poked h.canPush_inner).sA (.inl (.inl (M.fB z))))) ≤ 1
    rw [h.sA_inl_other hz]
    exact h.half_behind_le hz hp h1 h3
  along_next := by
    rw [h.sA_sB_inl_other hz hp h2]
    exact h.along_inl.2 hz.along_next

end Other

end CanDouble

end FurtherProofs.BorderedSlides

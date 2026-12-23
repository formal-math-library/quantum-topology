/-
Faces between two circles that fingers keep.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.FingerAlgorithm

/-!
# Tracked faces

A strip between two beta circles, with marked faces beyond its two ends, is a set of unmarked faces
that have edges of the two circles alone and that one leaves across alpha edges only to marked
faces.  A finger may cut the strip, but only one of the two circles can do so, since fingers never
leave marked faces.  So the strip survives all fingers, and the algorithm makes squares of it.

## Main definitions

* `FurtherProofs.BorderedSlides.TrackedFaces`, `FurtherProofs.BorderedSlides.Tracking`: tracked
  faces between two circles.
* `FurtherProofs.BorderedSlides.Tracking.poke`: the tracked faces after a finger.

## Main results

* `FurtherProofs.BorderedSlides.exists_tracking`: the algorithm keeps tracked faces.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] LineMap.poke

/-- Faces between two beta circles of a map, each of them seen from one side, that one leaves across
alpha edges only to marked faces. -/
structure TrackedFaces (M : SquareMap) where
  /-- The darts on the side of the first circle. -/
  onI : M.Dart → Prop
  /-- The darts on the side of the second circle. -/
  onJ : M.Dart → Prop
  /-- The darts in the tracked faces. -/
  inside : M.Dart → Prop
  /-- The side of the first circle goes on along its edges. -/
  onI_sB : ∀ x, onI (M.sB x) ↔ onI x
  /-- The side of the first circle goes on at its crossings. -/
  onI_fA : ∀ x, onI (M.fA x) ↔ onI x
  /-- The side of the second circle goes on along its edges. -/
  onJ_sB : ∀ x, onJ (M.sB x) ↔ onJ x
  /-- The side of the second circle goes on at its crossings. -/
  onJ_fA : ∀ x, onJ (M.fA x) ↔ onJ x
  /-- The other side of the first circle belongs to neither side. -/
  not_onI_fB : ∀ x, onI x → ¬ onI (M.fB x) ∧ ¬ onJ (M.fB x)
  /-- The other side of the second circle belongs to neither side. -/
  not_onJ_fB : ∀ x, onJ x → ¬ onI (M.fB x) ∧ ¬ onJ (M.fB x)
  /-- The two circles are different. -/
  not_onJ : ∀ x, onI x → ¬ onJ x
  /-- Whole faces are tracked. -/
  inside_sA : ∀ x, inside (M.sA x) ↔ inside x
  /-- Whole faces are tracked. -/
  inside_sB : ∀ x, inside (M.sB x) ↔ inside x
  /-- The tracked faces are unmarked. -/
  not_marked : ∀ x, inside x → ¬ M.marked x
  /-- Their beta edges belong to the two sides. -/
  onI_or_onJ : ∀ x, inside x → onI x ∨ onJ x
  /-- Beyond their alpha edges are tracked and marked faces. -/
  beyond : ∀ x, inside x → inside (M.fA x) ∨ M.marked (M.fA x)

/-- **Tracked faces** between two beta circles of a map, two of them side by side. -/
structure Tracking (M : SquareMap) extends TrackedFaces M where
  /-- An alpha edge from the first circle to the second one has tracked faces on both sides, and an
  unmarked face is behind the first circle at its end. -/
  exists_core : ∃ x, inside x ∧ inside (M.fA x) ∧ onI x ∧ onJ (M.sA x) ∧ ¬ M.marked (M.fB x)

/-- The labels of faces after a finger: the darts beside the finger have the labels of the faces
that it crosses, and those inside it the label of the face from which it comes. -/
def pokeInside {M : SquareMap} {t a : M.Dart} (h : M.CanPush t fun _ : Fin 1 => a)
    (p : M.Dart → Prop) : (poked h).Dart → Prop
  | .inl x => p x
  | .inr (_, _, _, true) => p (M.fB t)
  | .inr (_, _, false, false) => p t
  | .inr (_, _, true, false) => p (M.fA a)

variable {M : SquareMap} {t a : M.Dart} (h : M.CanPush t fun _ : Fin 1 => a)

namespace Tracking

/-- A side of the map after a finger, given the property that describes it before: the finger has
the two sides of its edge. -/
def pokeSide (p : M.Dart → Prop) : (poked h).Dart → Prop
  | .inl x => p x
  | .inr (_, _, _, false) => p t
  | .inr (_, _, _, true) => p (M.fB t)

/-- A side goes on along the finger. -/
theorem pokeSide_sB {p : M.Dart → Prop} (hp : ∀ x, p (M.sB x) ↔ p x) (y : (poked h).Dart) :
    pokeSide h p ((poked h).sB y) ↔ pokeSide h p y := by
  have hend : ∀ e k, p (betaEnd t (e, k)) ↔ pokeSide h p (.inr (0, e, false, k)) := fun e k => by
    cases e <;> cases k <;> simp [betaEnd, pokeSide, hp, ← M.sB_fB]
  rcases y with x | ⟨i, e, _ | _, k⟩
  · by_cases hx : ∃ q, betaEnd t q = x
    · obtain ⟨⟨e, k⟩, rfl⟩ := hx
      exact push_sB_betaEnd h e k ▸ (hend e k).symm
    · exact push_sB_inl h hx ▸ hp x
  all_goals obtain rfl := Fin.fin_one_eq_zero i
  · exact push_sB_zero h e k ▸ hend e k
  · rw [sB_tipDart h e k]
    cases k <;> exact Iff.rfl

/-- A side goes on at the crossings of the finger. -/
theorem pokeSide_fA {p : M.Dart → Prop} (hp : ∀ x, p (M.fA x) ↔ p x) (y : (poked h).Dart) :
    pokeSide h p ((poked h).fA y) ↔ pokeSide h p y := by
  rcases y with x | ⟨i, e, f, _ | _⟩
  exacts [hp x, Iff.rfl, Iff.rfl]

end Tracking

open Tracking

namespace TrackedFaces

variable (T : TrackedFaces M)

/-- Whole faces are tracked. -/
theorem inside_iff {x y : M.Dart} (h : M.SameFace x y) : T.inside x ↔ T.inside y := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rcases s with rfl | rfl
    exacts [ih.trans (T.inside_sA _).symm, ih.trans (T.inside_sB _).symm]

variable (hs : M.SameFace t a)

include hs in
/-- The old ends of the crossed edge are tracked like the new crossings there. -/
theorem inside_alphaEnd (e f : Bool) :
    T.inside (alphaEnd (fun _ : Fin 1 => a) (0, e, f)) ↔
      pokeInside h T.inside (.inr (0, e, f, false)) := by
  cases f
  · exact (T.inside_iff (hs.trans (sameFace_near e))).symm
  · exact (T.inside_iff (sameFace_beyond e)).symm

/-- The old ends of the pushed edge are tracked like the new crossings there. -/
theorem inside_betaEnd (e k : Bool) :
    T.inside (betaEnd t (e, k)) ↔ pokeInside h T.inside (.inr (0, e, false, k)) := by
  cases e <;> cases k <;> simp [betaEnd, pokeInside, T.inside_sB, ← M.sB_fB]

include h hs in
/-- If the face beyond the crossed edge is tracked, then so is the face of the finger. -/
theorem inside_of_inside_fA (hx : T.inside (M.fA a)) : T.inside t :=
  (T.inside_iff hs).2 (((M.fA_fA a) ▸ T.beyond _ hx).resolve_right (h.not_marked_near 0))

/-- The faces after a finger. -/
def poke : TrackedFaces (poked h) where
  onI := pokeSide h T.onI
  onJ := pokeSide h T.onJ
  inside := pokeInside h T.inside
  onI_sB := pokeSide_sB h T.onI_sB
  onI_fA := pokeSide_fA h T.onI_fA
  onJ_sB := pokeSide_sB h T.onJ_sB
  onJ_fA := pokeSide_fA h T.onJ_fA
  not_onI_fB := by
    have h₁ : T.onI (M.fB t) → ¬ T.onI t ∧ ¬ T.onJ t := by simpa using T.not_onI_fB (M.fB t)
    rintro (x | ⟨i, e, f, _ | _⟩) hx
    exacts [T.not_onI_fB x hx, T.not_onI_fB t hx, h₁ hx]
  not_onJ_fB := by
    have h₁ : T.onJ (M.fB t) → ¬ T.onI t ∧ ¬ T.onJ t := by simpa using T.not_onJ_fB (M.fB t)
    rintro (x | ⟨i, e, f, _ | _⟩) hx
    exacts [T.not_onJ_fB x hx, T.not_onJ_fB t hx, h₁ hx]
  not_onJ := by
    rintro (x | ⟨i, e, f, _ | _⟩) hx
    exacts [T.not_onJ x hx, T.not_onJ t hx, T.not_onJ _ hx]
  inside_sA := by
    rintro (x | ⟨i, e, f, _ | _⟩)
    · by_cases hx : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = x
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
        obtain rfl := Fin.fin_one_eq_zero i
        exact push_sA_alphaEnd h 0 e f ▸ (T.inside_alphaEnd h hs e f).symm
      · exact push_sA_inl h hx ▸ T.inside_sA x
    · obtain rfl := Fin.fin_one_eq_zero i
      exact T.inside_alphaEnd h hs e f
    · cases f <;> exact Iff.rfl
  inside_sB := by
    rintro (x | ⟨i, e, _ | _, k⟩)
    · by_cases hx : ∃ q, betaEnd t q = x
      · obtain ⟨⟨e, k⟩, rfl⟩ := hx
        exact push_sB_betaEnd h e k ▸ (T.inside_betaEnd h e k).symm
      · exact push_sB_inl h hx ▸ T.inside_sB x
    all_goals obtain rfl := Fin.fin_one_eq_zero i
    · exact push_sB_zero h e k ▸ T.inside_betaEnd h e k
    · rw [sB_tipDart h e k]
      cases k <;> exact Iff.rfl
  not_marked := by
    rintro (x | ⟨i, e, _ | _, _ | _⟩) hx hm
    exacts [T.not_marked x hx hm, hm, T.not_marked _ hx hm.2, T.not_marked _ hx hm, hm]
  onI_or_onJ := by
    rintro (x | ⟨i, e, _ | _, _ | _⟩) hx
    · exact T.onI_or_onJ x hx
    · exact T.onI_or_onJ t hx
    · exact T.onI_or_onJ _ hx
    · exact T.onI_or_onJ t (T.inside_of_inside_fA h hs hx)
    · exact T.onI_or_onJ _ hx
  beyond := by
    rintro (x | ⟨i, e, _ | _, _ | _⟩) hx
    · exact T.beyond x hx
    · exact T.beyond a ((T.inside_iff hs).1 hx)
    · exact .inl hx
    · exact .inl (T.inside_of_inside_fA h hs hx)
    · exact .inl hx

end TrackedFaces

/-- **The tracked faces after a finger.** -/
def Tracking.poke (T : Tracking M) (hs : M.SameFace t a) : Tracking (poked h) where
  toTrackedFaces := T.toTrackedFaces.poke h hs
  exists_core := by
    obtain ⟨x, hx, hx', hI, hJ, hm⟩ := T.exists_core
    by_cases hxa : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = x
    swap
    · exact ⟨.inl x, hx, hx', hI, push_sA_inl h hxa ▸ hJ, hm⟩
    obtain ⟨⟨i, e, f⟩, rfl⟩ := hxa
    obtain rfl := Fin.fin_one_eq_zero i
    have hfA : ∀ e, M.fA (alphaEnd (fun _ : Fin 1 => a) (0, e, f)) =
        alphaEnd (fun _ : Fin 1 => a) (0, e, !f) := fun e => by
      cases e <;> cases f <;> simp [alphaEnd]
    rw [hfA] at hx'
    rw [sA_alphaEnd] at hJ
    have hin : ∀ f', T.inside (alphaEnd (fun _ : Fin 1 => a) (0, e, f')) := fun f' => by
      cases f <;> cases f' <;> assumption
    have ht : T.inside t := (T.inside_alphaEnd h hs e false).1 (hin false)
    rcases T.onI_or_onJ t ht with hI' | hJ'
    · refine ⟨.inr (0, !e, true, false), (T.inside_alphaEnd h hs e true).1 (hin true), ht, hI', ?_,
        id⟩
      show T.onJ (alphaEnd (fun _ : Fin 1 => a) (0, !e, true))
      cases f
      exacts [hfA (!e) ▸ (T.onJ_fA _).2 hJ, hJ]
    · exact ⟨.inl _, hx, (congrArg T.inside (hfA e)).mpr hx', hI,
        push_sA_alphaEnd h 0 e f ▸ hJ', hm⟩

/-- **The algorithm keeps tracked faces**: fingers lead to a map with only bigons and squares off
the marked faces, in which every side of a beta line meets a marked face, with tracked faces.  The
tracked faces may have further properties that fingers of free beta edges keep. -/
theorem exists_tracking {P : LineMap → Prop} (hP : IsFingerClass P)
    {Q : (L : LineMap) → Tracking L.toMap → Prop}
    (hQ : ∀ {L : LineMap} {T : Tracking L.toMap}, P L → Q L T → ∀ {t a : L.toMap.Dart}
      (h : L.toMap.CanPush t fun _ : Fin 1 => a) (hs : L.toMap.SameFace t a), ¬ L.fixedB t →
        Q (L.poke h) (T.poke h hs))
    {L : LineMap} (hL : P L) {T : Tracking L.toMap} (hT : Q L T) :
    ∃ (L' : LineMap) (T' : Tracking L'.toMap), P L' ∧ Q L' T' ∧ IsSided L'.toMap ∧
      ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 := by
  set P₁ : LineMap → Prop := fun L => P L ∧ ∃ T, Q L T
  have hP₁ : IsFingerClass P₁ :=
    { poke := fun ⟨hL, _, hT⟩ _ _ h hs free => ⟨hP.poke hL h hs free, _, hQ hL hT h hs free⟩
      isCoveredAcross := fun hL => hP.isCoveredAcross hL.1
      isCovered_swap := fun hL => hP.isCovered_swap hL.1
      fixedA := fun hL => hP.fixedA hL.1
      fixedB_fB := fun hL => hP.fixedB_fB hL.1
      fixedB_sB := fun hL => hP.fixedB_sB hL.1
      side := fun hL => hP.side hL.1 }
  obtain ⟨L₀, hL₀, hs₀⟩ := exists_isSided hP₁.poke hP₁.isCovered_swap hP₁.side ⟨hL, T, hT⟩
  have hP₂ : IsFingerClass fun L => P₁ L ∧ IsSided L.toMap :=
    { poke := fun hL _ _ h hs free => ⟨hP₁.poke hL.1 h hs free, hL.2.poke h⟩
      isCoveredAcross := fun hL => hP₁.isCoveredAcross hL.1
      isCovered_swap := fun hL => hP₁.isCovered_swap hL.1
      fixedA := fun hL => hP₁.fixedA hL.1
      fixedB_fB := fun hL => hP₁.fixedB_fB hL.1
      fixedB_sB := fun hL => hP₁.fixedB_sB hL.1
      side := fun hL => hP₁.side hL.1 }
  obtain ⟨L', ⟨⟨hL', T', hT'⟩, hs'⟩, hn⟩ := exists_half_le_two hP₂ ⟨hL₀, hs₀⟩
  exact ⟨L', T', hL', hT', hs', hn⟩

end FurtherProofs.BorderedSlides

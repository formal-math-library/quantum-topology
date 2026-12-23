/-
Fronts of double fingers between two beta circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Tracked

/-!
# Fronts of double fingers

A double finger consists of a finger of one circle and, inside it, a finger of another one.  At its
end there is a tracked square between the two circles, with a bigon behind its inner edge: this is a
front.  When the face before a front is marked, the front is the site of a slide.

## Main definitions

* `FurtherProofs.BorderedSlides.Tracking.along`: the sides of the two circles.
* `FurtherProofs.BorderedSlides.IsFront`: the end of a double finger.

## Main results

* `FurtherProofs.BorderedSlides.IsFront.sA_eq_innerEnd`: the bigon behind the inner edge.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap}

namespace Tracking

variable (T : Tracking M) {b b' : Bool} {x : M.Dart}

/-- The darts on the side of the first or of the second circle. -/
def along (b : Bool) : M.Dart → Prop :=
  cond b T.onI T.onJ

/-- A side goes on along its edges. -/
theorem along_sB : T.along b (M.sB x) ↔ T.along b x := by
  cases b
  exacts [T.onJ_sB x, T.onI_sB x]

/-- A side goes on at its crossings. -/
theorem along_fA : T.along b (M.fA x) ↔ T.along b x := by
  cases b
  exacts [T.onJ_fA x, T.onI_fA x]

variable {T}

/-- Behind a circle there is neither side. -/
theorem not_along_fB (h : T.along b x) : ¬ T.along b' (M.fB x) := by
  have key : ¬ T.onI (M.fB x) ∧ ¬ T.onJ (M.fB x) := by
    cases b
    exacts [T.not_onJ_fB x h, T.not_onI_fB x h]
  cases b'
  exacts [key.2, key.1]

/-- The two sides are different. -/
theorem eq_of_along (h : T.along b x) (h' : T.along b' x) : b = b' := by
  cases b <;> cases b'
  exacts [rfl, absurd h (T.not_onJ x h'), absurd h' (T.not_onJ x h), rfl]

/-- The two sides are different. -/
theorem not_along_not (h : T.along b x) : ¬ T.along (!b) x := fun h' => by
  have := eq_of_along h h'
  cases b <;> simp at this

/-- Behind a tracked face there is none. -/
theorem not_inside_fB (h : T.inside x) : ¬ T.inside (M.fB x) := fun h' => by
  obtain ⟨b, hb⟩ : ∃ b, T.along b x := (T.onI_or_onJ x h).elim (⟨true, ·⟩) (⟨false, ·⟩)
  obtain ⟨b', hb'⟩ : ∃ b, T.along b (M.fB x) :=
    (T.onI_or_onJ _ h').elim (⟨true, ·⟩) (⟨false, ·⟩)
  exact not_along_fB hb hb'

/-- A face between the two circles is not a bigon. -/
theorem two_le_half (h : T.along b x) (h' : T.along (!b) (M.sA x)) : 2 ≤ M.half x := by
  by_contra hlt
  have h1 : M.half x = 1 := by
    have := half_pos x
    omega
  have h2 : M.sA x = M.sB x := by
    have : M.rot x = x := minimalPeriod_eq_one_iff_isFixedPt.1 h1
    rw [← M.sB_sB (M.sA x)]
    exact congrArg M.sB this
  exact not_along_not (T.along_sB.2 h) (h2 ▸ h')

end Tracking

variable (M) in
/-- The other end of the inner edge of a front, seen from behind. -/
def innerEnd (s : M.Dart) : M.Dart := M.sB (M.fB (M.sA (M.fB s)))

/-- Behind the inner edge. -/
theorem Tracking.along_fB_innerEnd {T : Tracking M} {b : Bool} {s : M.Dart}
    (h : T.along b (M.sA (M.fB s))) : T.along b (M.fB (innerEnd M s)) := by
  rw [innerEnd, ← M.sB_fB, T.along_sB, M.fB_fB]
  exact h

/-- **The front of a double finger**: `M.fB s` is on the outer edge of a tracked square, and behind
the inner edge there is an unmarked bigon.  The next edge behind the outer circle is its own. -/
structure IsFront (T : Tracking M) (b : Bool) (s : M.Dart) : Prop where
  /-- The square is tracked. -/
  inside : T.inside (M.fB s)
  /-- The outer edge. -/
  along : T.along b (M.fB s)
  /-- The inner edge. -/
  along_sA : T.along (!b) (M.sA (M.fB s))
  /-- The face behind the inner edge is unmarked. -/
  not_marked : ¬ M.marked (M.fB (M.sA (M.fB s)))
  /-- The face behind the inner edge is a bigon. -/
  half_le : M.half (M.fB (M.sA (M.fB s))) ≤ 1
  /-- The next edge behind the outer circle. -/
  along_next : T.along b (M.fB (M.sA (M.sB s)))

namespace IsFront

variable {T : Tracking M} {b : Bool} {s : M.Dart} (h : IsFront T b s)
include h

/-- The face behind the inner edge has two darts. -/
theorem sA_eq_innerEnd : M.sA (M.fB (M.sA (M.fB s))) = innerEnd M s := by
  have h1 : M.half (M.fB (M.sA (M.fB s))) = 1 := le_antisymm h.half_le (half_pos _)
  have h2 : M.rot (M.fB (M.sA (M.fB s))) = M.fB (M.sA (M.fB s)) :=
    minimalPeriod_eq_one_iff_isFixedPt.1 h1
  rw [← M.sB_sB (M.sA _)]
  exact congrArg M.sB h2

/-- The darts behind the inner edge. -/
theorem eq_or_eq {x : M.Dart} (hx : M.SameFace (M.fB (M.sA (M.fB s))) x) :
    x = M.fB (M.sA (M.fB s)) ∨ x = innerEnd M s := by
  refine hx.mem_of_closed (T := {M.fB (M.sA (M.fB s)), innerEnd M s}) ?_ (.inl rfl)
  rintro y (rfl | rfl)
  · exact ⟨.inr h.sA_eq_innerEnd, .inr rfl⟩
  · exact ⟨.inl (by rw [← h.sA_eq_innerEnd, M.sA_sA]), .inl (M.sB_sB _)⟩

end IsFront

/-- Along a side one comes from `x` to a marked face after `n` edges, and not before to a dart
of `F`. -/
def Leads (F : Set M.Dart) : ℕ → M.Dart → Prop
  | 0, x => M.marked x
  | n + 1, x => x ∉ F ∧ Leads F n (M.fA (M.sB x))

/-- The way begins off `F` or at its end. -/
theorem Leads.notMem_or_marked {F : Set M.Dart} {n : ℕ} {x : M.Dart} (h : Leads F n x) :
    x ∉ F ∨ M.marked x := by
  cases n
  exacts [.inr h, .inl h.1]

end FurtherProofs.BorderedSlides

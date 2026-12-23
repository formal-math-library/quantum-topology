/-
The order of two ends round a splitting vertex.
-/
import Canon.Lemmas.CategoryTheory.BraidSlideExchange
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingChord
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingStanding

/-!
# The order of two ends

Two ends at stops stand in the word in the order of their ranks, the higher rank further left. In
this configuration two chords of one sheet that do not interleave form a square, and a standing
end is an end at the middle of its leg.

## Main definitions

* `FusionTheory.SplittingVertex.conf`: the configuration of two ends.
* `FusionTheory.SplittingVertex.Chord.NoCross`: two chords that do not cross in one sheet.

## Main results

* `FusionTheory.SplittingVertex.Chord.squareOK`: two chords that do not cross form a square.
* `FusionTheory.SplittingVertex.standSlot_eq_conf`: a standing end is an end on its middle.
-/

open CategoryTheory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u}

namespace SplittingVertex

/-- The configuration of two ends at two stops. -/
def conf (x y : Stop) : Slot :=
  gapSlot (gap x.pos) (gap y.pos) (decide (x.rank ≤ y.rank))

/-- The gap of the first end does not depend on the second stop. -/
theorem gapFirst_conf (x y y' : Stop) : (conf x y).gapFirst = (conf x y').gapFirst :=
  (gapFirst_gapSlot _ _ _).trans (gapFirst_gapSlot _ _ _).symm

/-- The gap of the second end does not depend on the first stop. -/
theorem gapSecond_conf (x x' y : Stop) : (conf x y).gapSecond = (conf x' y).gapSecond :=
  (gapSecond_gapSlot _ _ _).trans (gapSecond_gapSlot _ _ _).symm

/-- The second end is the left one exactly when its rank is not lower. -/
theorem secondBefore_conf (x y : Stop) : (conf x y).secondBefore = decide (x.rank ≤ y.rank) := by
  rw [conf, secondBefore_gapSlot]
  by_cases h : gap x.pos = gap y.pos
  · simp [h]
  · rw [decide_eq_false (Ne.symm h), Bool.false_and, Bool.or_false, decide_eq_decide]
    refine ⟨fun hlt => le_of_not_gt fun hr => ?_, fun hle => lt_of_le_of_ne (gap_pos_le hle)
      (Ne.symm h)⟩
    exact absurd (gap_pos_le hr.le) (not_le.2 hlt)

/-- Two ends at one stop are adjacent, the second on the left. -/
theorem adjSlot_eq_conf (x : Stop) : adjSlot true (gap x.pos) = conf x x := by
  rw [conf, decide_eq_true le_rfl]
  generalize gap x.pos = i
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Slot.behind ih

/-- A standing end on the first or second leg is an end on the middle, the other one left of it at
a tie. -/
theorem standSlot_eq_gapSlot : ∀ {d : Leg} (g : ℕ),
    standSlot d g = gapSlot (gap (d, true)) g (!decide (d = .root))
  | .root, 0 => rfl
  | .root, _ + 1 => rfl
  | .fst, 0 => rfl
  | .fst, _ + 1 => rfl
  | .snd, 0 => rfl
  | .snd, 1 => rfl
  | .snd, _ + 2 => rfl

/-- A standing end is an end on the middle of its leg. -/
theorem standSlot_eq_conf {x y : Stop} (hx : x.corner = false)
    (hy : y.corner = true ∨ y.leg ≠ x.leg) :
    standSlot x.leg (gap y.pos) = conf x y := by
  obtain ⟨d, k, i⟩ := x
  obtain ⟨l, k', i'⟩ := y
  subst hx
  rw [standSlot_eq_gapSlot, conf]
  cases d <;> cases l <;> cases k' <;>
    first
    | (simp at hy; done)
    | (simp [Stop.pos, Stop.rank, Stop.side, gap, gapSlot, Prod.Lex.toLex_le_toLex])

/-- A standing end on the first or second leg and another one at its stop: the second is left. -/
theorem standSlot_eq_conf_self {x : Stop} (hx : x.corner = false) (hd : x.leg ≠ .root) :
    standSlot x.leg (gap x.pos) = conf x x := by
  obtain ⟨d, k, i⟩ := x
  subst hx
  rw [standSlot_eq_gapSlot, conf]
  cases d <;> simp [Stop.pos] at hd ⊢

/-- Two chords that do not cross: they lie in different sheets, or have four different end points
that do not interleave. -/
def Chord.NoCross (c d : Chord) : Prop :=
  c.over = d.over →
    (c.src.rank ≠ d.src.rank ∧ c.src.rank ≠ d.tgt.rank ∧ c.tgt.rank ≠ d.src.rank ∧
        c.tgt.rank ≠ d.tgt.rank) ∧
      ((c.src.rank < d.src.rank ↔ d.src.rank < c.tgt.rank) ↔
        (c.src.rank < d.tgt.rank ↔ d.tgt.rank < c.tgt.rank))

/-- Two chords that do not cross form a square. -/
theorem Chord.squareOK {c d : Chord} (h : c.NoCross d) :
    SquareOK conf (c.over, c.src, c.tgt) (d.over, d.src, d.tgt) := by
  by_cases ho : c.over = d.over
  · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := h ho
    refine Or.inr ?_
    simp only [secondBefore_conf, decide_eq_decide]
    grind
  · exact Or.inl ho

end SplittingVertex

end FusionTheory

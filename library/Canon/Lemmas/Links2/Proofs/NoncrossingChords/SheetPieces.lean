/-
The pairings read from a pattern as noncrossing families of chords.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Pieces
import Canon.Published2.NoncrossingChords

/-!
# The pairings read from a pattern

A pattern on the pages of an arc presentation gives, at every level, a pairing of the points of that
level, which are ordered along the binding.  The condition of the proof that these pairings do not
interleave says that the chords joining the partners are a noncrossing family on the line, closed up
to a circle.

## Main results

* `Published2.Links.NoncrossingChords.isNoncrossing_iff`
-/

namespace Published2.Links.NoncrossingChords

open LowDimensionalTopology LowDimensionalTopology.Matching

/-- **Noncrossing pairings.** The pairings that a pattern gives are noncrossing in the sense of the
proof exactly when at every level the chords between partners, at their places along the binding,
are a noncrossing family in the official sense for the circular order of the line. -/
theorem isNoncrossing_iff {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V} {n : ℕ}
    {P : K.Pattern} {R : Rim n} (D : SheetPieces P R) :
    D.IsNoncrossing ↔ letI := LinearOrder.toCircularOrder (ℤ ×ₗ ℤ)
      ∀ k, Published2.NoncrossingChords.IsNoncrossing fun p : R.levelPts D.pts k =>
        s(R.key p, R.key (D.mate k p)) := by
  refine forall_congr' fun k => ⟨fun h i j a b x y hi hj h₁ h₂ => ?_, fun h p hp q hq hpq hqm => ?_⟩
  · obtain ⟨p, hp⟩ := i
    obtain ⟨q, hq⟩ := j
    -- the condition of the proof does not depend on which ends of the chords come first
    have e : ∀ {a b x y}, s(R.key p, R.key (D.mate k p)) = s(a, b) →
        s(R.key q, R.key (D.mate k q)) = s(x, y) → a < x → x < b → a < y ∧ y < b := by
      intro a b x y hi hj
      have hp' := (D.pos_mate hp).1
      have hq' := (D.pos_mate hq).1
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.1 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h p hp q hq
      · simpa only [D.mate_mate hq] using h p hp _ hq'
      · simpa only [D.mate_mate hp] using h _ hp' q hq
      · simpa only [D.mate_mate hp, D.mate_mate hq] using h _ hp' _ hq'
    have e' := e (hi.trans Sym2.eq_swap) (hj.trans Sym2.eq_swap)
    rcases h₁ with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩
    · obtain ⟨h₄, h₅⟩ := e hi hj h₁ h₃
      rcases h₂ with ⟨h₂, h₆⟩ | ⟨h₂, h₆⟩ | ⟨h₂, h₆⟩
      exacts [(h₅.trans h₂).false, (h₄.trans h₂).false, (h₅.trans h₆).false]
    · rcases h₂ with ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩
      exacts [((e' h₂ h₄).1.trans h₁).false, (h₃.trans h₄).false, (h₃.trans h₂).false]
    · rcases h₂ with ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩
      exacts [((e' h₂ h₄).2.trans h₃).false, (h₁.trans h₄).false, (h₁.trans h₂).false]
  · have h' := h ⟨p, hp⟩ ⟨q, hq⟩ _ _ _ _ rfl rfl (.inl ⟨hpq, hqm⟩)
    refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt => h' (.inr (.inl ⟨hlt, hpq.trans hqm⟩))) fun e => ?_,
      lt_of_le_of_ne (not_lt.1 fun hlt => h' (.inr (.inr ⟨hpq.trans hqm, hlt⟩))) fun e => ?_⟩
    · rw [R.key_injective e, D.mate_mate hq] at hqm
      exact hqm.false
    · rw [← D.mate_mate hq, R.key_injective e, D.mate_mate hp] at hpq
      exact hpq.false

end Published2.Links.NoncrossingChords

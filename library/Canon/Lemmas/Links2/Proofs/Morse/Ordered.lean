import Canon.Lemmas.Links2.Proofs.Morse.Adapted
import Canon.Published2.Morse.Ordered

/-!
# Morse functions with handles in the order of their indices

The proofs cut a filling of a closed three-manifold at two levels `a < b` of an adapted Morse
function, `Canon.Bordism.IsOrderedMorse`: the critical points of index at most one lie below `a`,
those of index two between `a` and `b`, and the others above `b`. Officially `a` separates the
critical points at the index one, and `b` separates them at the index two.

## Main result

* `Published2.Links.Morse.isOrderedMorse_iff`
-/

open Canon (collarModel)
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {X : Canon.ClosedOrientedManifold 3}

/-- **The dividing levels are separating levels.** Let `f` be an adapted Morse function on a filling
of a closed three-manifold, and let `0 < a < b < 1`. Then `f` is ordered by `a` and `b` in the sense
of the proofs exactly when `a` officially separates the critical points of index at most one from
the others, and `b` those of index at most two. -/
theorem isOrderedMorse_iff (W : Canon.Bordism X (.empty 3)) (f : W.carrier → ℝ) (a b : ℝ) :
    W.IsOrderedMorse f a b ↔
      (Canon.IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary ∧ 0 < a ∧ a < b ∧ b < 1) ∧
        Morse.IsSeparatingLevel (collarModel 3) f 1 a ∧
        Morse.IsSeparatingLevel (collarModel 3) f 2 b := by
  -- critical points are interior, where the two indices agree
  have key (hf : Canon.IsMorseFunction (collarModel 3) f) (x : W.carrier)
      (hx : Canon.IsCriticalPoint (collarModel 3) f x) :
      Canon.hessianIndex (collarModel 3) f x = Manifold.morseIndexB (collarModel 3) f x ∧
        Manifold.IsNondegenerateCriticalPointB (collarModel 3) f x :=
    ⟨hessianIndex_eq_morseIndexB f (hf.2 x hx).1,
      (isNondegenerateCriticalPoint_iff (hf.1.contMDiffAt.of_le (by norm_cast))).1 (hf.2 x hx)⟩
  constructor
  · intro h
    have hf := h.isAdapted.isMorse
    have hi (x : W.carrier) (hx : Canon.IsCriticalPoint (collarModel 3) f x) :
        f x < a ∧ Manifold.morseIndexB (collarModel 3) f x ≤ 1 ∨
          (a < f x ∧ f x < b) ∧ Manifold.morseIndexB (collarModel 3) f x = 2 ∨
          b < f x ∧ 3 ≤ Manifold.morseIndexB (collarModel 3) f x := by
      rw [← (key hf x hx).1]
      obtain ⟨h₁, h₂⟩ := h.ne_value x hx
      rcases h₁.lt_or_gt with h₁ | h₁
      · exact .inl ⟨h₁, h.index_low x hx h₁⟩
      rcases h₂.lt_or_gt with h₂ | h₂
      · exact .inr (.inl ⟨⟨h₁, h₂⟩, h.index_middle x hx ⟨h₁, h₂⟩⟩)
      · exact .inr (.inr ⟨h₂, h.index_high x hx h₂⟩)
    have hab := h.lt
    refine ⟨⟨h.isAdapted, h.zero_lt, hab, h.lt_one⟩, ⟨hf.1, fun x hx => (key hf x hx).2,
      fun x hx h' => ?_, fun x hx h' => ?_⟩, ⟨hf.1, fun x hx => (key hf x hx).2,
      fun x hx h' => ?_, fun x hx h' => ?_⟩⟩ <;>
    rcases hi x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> first | omega | linarith
  · rintro ⟨⟨h, h₀, hab, h₁⟩, ha, hb⟩
    have hf := h.isMorse
    refine ⟨h, h₀, hab, h₁, fun x hx => ?_, fun x hx h' => ?_, fun x hx h' => ?_,
      fun x hx h' => ?_⟩
    all_goals
      have h₂ := ha.lt_of_le x hx
      have h₃ := ha.lt_of_lt x hx
      have h₄ := hb.lt_of_le x hx
      have h₅ := hb.lt_of_lt x hx
      rw [← (key hf x hx).1] at h₂ h₃ h₄ h₅
    · exact ⟨(le_or_gt _ 1).elim (fun i => (h₂ i).ne) fun i => (h₃ i).ne',
        (le_or_gt _ 2).elim (fun i => (h₄ i).ne) fun i => (h₅ i).ne'⟩
    · exact not_lt.1 fun i => (h₃ i).not_gt h'
    · exact le_antisymm (not_lt.1 fun i => (h₅ i).not_gt h'.2)
        (not_le.1 fun i => (h₂ i).not_gt h'.1)
    · exact not_le.1 fun i => (h₄ i).not_gt h'

end Published2.Links.Morse

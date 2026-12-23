/-
The regions of the surface of a trisection datum that have two sides.
-/
import Canon.Lemmas.Links2.TrisectionCode.Moves

/-!
# Regions with two sides

The curves of a trisection datum have a ribbon neighbourhood, whose boundary circles can be filled
with discs.  On the boundary of such a disc one goes along a segment of a curve, turns left at the
crossing at its end, goes along a segment of the other curve, and so on.  Two crossings bound a
bigon exactly when one of the discs has two sides, with these two crossings as its corners.

## Main definitions

* `Published2.TrisectionCode.IsSegment D c i s x y`: a segment of a curve from `x` to `y`.
* `Published2.TrisectionCode.leftTurn D x c s`: the turn to the left at a crossing.

## Main results

* `Published2.TrisectionCode.isBigon_iff_exists_segments`: bigons are discs with two sides.
-/

open Trisection

namespace Published2.TrisectionCode

attribute [local instance] lawfulBEq_sum

variable {g : ℕ} {D : Code g} {x y : Crossing D} {c : Fin 3} {i : Fin g} {s : ℤˣ}

/-- The curve `i` of the colour `c` has a segment from the crossing `x` to the next crossing `y`,
forwards for `s = 1` and backwards for `s = -1`. If it has no crossing but `x`, that is the next
one. -/
def IsSegment (D : Code g) (c : Fin 3) (i : Fin g) (s : ℤˣ) (x y : Crossing D) : Prop :=
  (∃ l, (crossings D c i).IsRotated (if s = 1 then x :: y :: l else y :: x :: l)) ∨
    x = y ∧ crossings D c i = [x]

/-- Who arrives at the crossing `x` on the curve of the colour `c` in the direction `s` and turns
left leaves on the other curve, with this colour and in this direction. -/
def leftTurn (D : Code g) (x : Crossing D) (c : Fin 3) (s : ℤˣ) : Fin 3 × ℤˣ :=
  if c = missed D x + 1 then (c + 1, sign D x * s) else (c - 1, -sign D x * s)

theorem IsSegment.mem_left (h : IsSegment D c i s x y) : x ∈ crossings D c i := by
  obtain ⟨l, h⟩ | ⟨-, h⟩ := h
  · split_ifs at h <;> exact h.mem_iff.2 (by simp)
  · simp [h]

/-- A segment can be run in both directions. -/
theorem IsSegment.neg (h : IsSegment D c i s x y) : IsSegment D c i (-s) y x := by
  obtain ⟨l, h⟩ | ⟨rfl, h⟩ := h
  · exact .inl ⟨l, by rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using h⟩
  · exact .inr ⟨rfl, h⟩

theorem IsSegment.mem_right (h : IsSegment D c i s x y) : y ∈ crossings D c i :=
  h.neg.mem_left

/-- Different ends of a segment are neighbours on the curve. -/
theorem IsSegment.exists_isRotated (h : IsSegment D c i s x y) (hxy : x ≠ y) : ∃ l,
    (crossings D c i).IsRotated (x :: y :: l) ∨ (crossings D c i).IsRotated (y :: x :: l) := by
  obtain ⟨l, h⟩ := h.resolve_right fun h => hxy h.1
  split_ifs at h
  exacts [⟨l, .inl h⟩, ⟨l, .inr h⟩]

/-- A crossing that lies on curves of two colours misses the third one. -/
theorem missed_eq {m : Fin 3} {j : Fin g} (hi : y ∈ crossings D (m + 1) i)
    (hj : y ∈ crossings D (m + 2) j) : missed D y = m := by
  have h₁ := ne_missed_of_mem hi
  have h₂ := ne_missed_of_mem hj
  omega

/-- **Bigons.**  Two crossings bound a bigon exactly when they are the corners of a region with two
sides: the segment of one curve from `x` to `y`, and, after a turn to the left, a segment of the
other curve back to `x`, where a turn to the left leads to the first side. -/
theorem isBigon_iff_exists_segments : IsBigon D x y ↔ ∃ (c : Fin 3) (i i' : Fin g) (s : ℤˣ),
    IsSegment D c i s x y ∧ IsSegment D (leftTurn D y c s).1 i' (leftTurn D y c s).2 y x ∧
      leftTurn D x (leftTurn D y c s).1 (leftTurn D y c s).2 = (c, s) := by
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨m, hm⟩ : ∃ m, missed D x = m := ⟨_, rfl⟩
    obtain ⟨i, hi, -⟩ := existsUnique_mem_crossings x (c := m + 1) (by omega)
    obtain ⟨j, hj, -⟩ := existsUnique_mem_crossings x (c := m + 2) (by omega)
    have key : ∀ {c i}, x ∈ crossings D c i → ∃ s, IsSegment D c i s x y := fun hx => by
      obtain ⟨l, hl | hl⟩ := h _ _ hx
      exacts [⟨1, .inl ⟨l, by simpa using hl⟩⟩, ⟨-1, .inl ⟨l, by simpa using hl⟩⟩]
    obtain ⟨s, hsi⟩ := key hi
    obtain ⟨t, htj⟩ := key hj
    have hy := missed_eq hsi.mem_right htj.mem_right
    have e₁ : m + 1 + 1 = m + 2 := by omega
    have e₂ : m + 2 - 1 = m + 1 := by omega
    have e₃ : m + 2 ≠ m + 1 := by omega
    by_cases hst : sign D y * s = -t
    · refine ⟨m + 1, i, j, s, hsi, ?_, ?_⟩
      · simpa [leftTurn, hy, e₁, hst] using htj.neg
      · rw [hs] at hst
        simp [leftTurn, hy, hm, hs, e₁, e₂, e₃, ← mul_assoc, Int.units_mul_self]
    · have hst' : -sign D y * t = -s := by
        rcases Int.units_eq_one_or (sign D y) with h | h <;>
          rcases Int.units_eq_one_or s with rfl | rfl <;>
            rcases Int.units_eq_one_or t with rfl | rfl <;> simp_all
      refine ⟨m + 2, j, i, t, htj, ?_, ?_⟩
      · simpa [leftTurn, hy, e₂, e₃, hst'] using hsi.neg
      · simp [leftTurn, hy, hm, hs, e₁, e₂, e₃, ← mul_assoc, Int.units_mul_self]
  · rintro ⟨c, i, i', s, h₁, h₂, h₃⟩
    obtain ⟨m, hm⟩ : ∃ m, missed D y = m := ⟨_, rfl⟩
    have hc := hm ▸ ne_missed_of_mem h₁.mem_right
    have e₁ : m + 1 + 1 = m + 2 := by omega
    have e₂ : m + 2 - 1 = m + 1 := by omega
    have e₃ : m + 2 ≠ m + 1 := by omega
    have key : ∀ {i j s t}, IsSegment D (m + 1) i s x y → IsSegment D (m + 2) j t x y →
        sign D y = -sign D x → IsBigon D x y := fun hi hj hs => ⟨hs, fun d k hk => by
      have hd := missed_eq hi.mem_left hj.mem_left ▸ ne_missed_of_mem hk
      have hxy : x ≠ y := fun h => units_ne_neg_self (sign D x) (h ▸ hs)
      obtain rfl | rfl : d = m + 1 ∨ d = m + 2 := by omega
      · exact eq_of_mem hk hi.mem_left ▸ hi.exists_isRotated hxy
      · exact eq_of_mem hk hj.mem_left ▸ hj.exists_isRotated hxy⟩
    obtain rfl | rfl : c = m + 1 ∨ c = m + 2 := by omega
    · simp only [leftTurn, hm, e₁, if_true] at h₂ h₃
      refine key h₁ h₂.neg ?_
      have h := congrArg Prod.snd h₃
      simp only [missed_eq h₁.mem_left h₂.mem_right, e₃, if_false] at h
      rcases Int.units_eq_one_or (sign D x) with hx | hx <;>
        rcases Int.units_eq_one_or (sign D y) with hy | hy <;>
          rcases Int.units_eq_one_or s with rfl | rfl <;> simp_all
    · simp only [leftTurn, hm, e₂, e₃, if_false] at h₂ h₃
      refine key h₂.neg h₁ ?_
      have h := congrArg Prod.snd h₃
      simp only [missed_eq h₂.mem_right h₁.mem_left, if_true] at h
      rcases Int.units_eq_one_or (sign D x) with hx | hx <;>
        rcases Int.units_eq_one_or (sign D y) with hy | hy <;>
          rcases Int.units_eq_one_or s with rfl | rfl <;> simp_all

end Published2.TrisectionCode

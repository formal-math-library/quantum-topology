/-
Periodic discrete sets of parameters: the break points of a closed polygon.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Break points of a closed piecewise linear path

The break points of a closed piecewise linear path of period `2π` form a set `B` of real numbers
that is nonempty, invariant under the shift by `2π`, and whose points are at least `γ > 0` apart
(`Knot.IsBreakSet B γ`).  Two consecutive break points bound a gap (`Knot.IsGap B a b`).  This
file proves that every parameter lies in a gap, and the elementary facts on the position of two
gaps, without numbering the break points.
-/

namespace Knot

/-- `IsBreakSet B γ` says that `B` is a set of break points of a closed path of period `2π`: it
is nonempty, invariant under the shifts by `2π` and `-2π`, and two of its points are at least
`γ > 0` apart. -/
structure IsBreakSet (B : Set ℝ) (γ : ℝ) : Prop where
  /-- The gap is positive. -/
  pos : 0 < γ
  /-- There is a break point. -/
  nonempty : B.Nonempty
  /-- The set is invariant under the shift by the period. -/
  add_mem : ∀ x ∈ B, x + 2 * Real.pi ∈ B
  /-- The set is invariant under the shift by the period backwards. -/
  sub_mem : ∀ x ∈ B, x - 2 * Real.pi ∈ B
  /-- Two break points are at least `γ` apart. -/
  gap : ∀ b ∈ B, ∀ b' ∈ B, b < b' → γ ≤ b' - b

/-- `IsGap B a b` says that `a < b` are consecutive points of `B`. -/
def IsGap (B : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ B ∧ b ∈ B ∧ a < b ∧ Set.Ioo a b ∩ B = ∅

namespace IsBreakSet

variable {B : Set ℝ} {γ : ℝ}

/-- A set of break points is invariant under the shifts by multiples of the period. -/
theorem add_int_mul_mem (h : IsBreakSet B γ) {x : ℝ} (hx : x ∈ B) (m : ℤ) :
    x + m * (2 * Real.pi) ∈ B := by
  induction m using Int.induction_on with
  | zero => simpa using hx
  | succ k ih =>
    have := h.add_mem _ ih
    have e : x + ((k : ℤ) + 1 : ℤ) * (2 * Real.pi) = x + (k : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    rw [e]
    exact this
  | pred k ih =>
    have := h.sub_mem _ ih
    have e : x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
        x + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi := by
      push_cast
      ring
    rw [e]
    exact this

/-- Every parameter has a last break point before it (or at it). -/
theorem exists_prev (h : IsBreakSet B γ) (x : ℝ) :
    ∃ a ∈ B, a ≤ x ∧ ∀ y ∈ B, y ≤ x → y ≤ a := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨b₀, hb₀⟩ := h.nonempty
  have hne : {y | y ∈ B ∧ y ≤ x}.Nonempty := by
    refine ⟨toIocMod hπ (x - 2 * Real.pi) b₀, ?_, ?_⟩
    · rw [← self_sub_toIocDiv_zsmul]
      have := h.add_int_mul_mem hb₀ (-toIocDiv hπ (x - 2 * Real.pi) b₀)
      have e : b₀ - toIocDiv hπ (x - 2 * Real.pi) b₀ • (2 * Real.pi) =
          b₀ + ((-toIocDiv hπ (x - 2 * Real.pi) b₀ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      exact this
    · have := (toIocMod_mem_Ioc hπ (x - 2 * Real.pi) b₀).2
      linarith
  have hbdd : BddAbove {y | y ∈ B ∧ y ≤ x} := ⟨x, fun y hy => hy.2⟩
  have hmem : sSup {y | y ∈ B ∧ y ≤ x} ∈ {y | y ∈ B ∧ y ≤ x} := by
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_lt_csSup hne
      (show sSup {y | y ∈ B ∧ y ≤ x} - γ < sSup {y | y ∈ B ∧ y ≤ x} by linarith [h.pos])
    have hsle := le_csSup hbdd hs
    rcases hsle.eq_or_lt with heq | hlt
    · rw [← heq]
      exact hs
    · obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hne hlt
      have hs'le := le_csSup hbdd hs'
      have := h.gap s hs.1 s' hs'.1 hss'
      linarith
  exact ⟨_, hmem.1, hmem.2, fun y hy hyx => le_csSup hbdd ⟨hy, hyx⟩⟩

/-- Every parameter has a first break point after it. -/
theorem exists_next (h : IsBreakSet B γ) (x : ℝ) :
    ∃ b ∈ B, x < b ∧ ∀ y ∈ B, x < y → b ≤ y := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨b₀, hb₀⟩ := h.nonempty
  have hne : {y | y ∈ B ∧ x < y}.Nonempty := by
    refine ⟨toIocMod hπ x b₀, ?_, ?_⟩
    · rw [← self_sub_toIocDiv_zsmul]
      have := h.add_int_mul_mem hb₀ (-toIocDiv hπ x b₀)
      have e : b₀ - toIocDiv hπ x b₀ • (2 * Real.pi) =
          b₀ + ((-toIocDiv hπ x b₀ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      exact this
    · exact (toIocMod_mem_Ioc hπ x b₀).1
  have hbdd : BddBelow {y | y ∈ B ∧ x < y} := ⟨x, fun y hy => hy.2.le⟩
  have hmem : sInf {y | y ∈ B ∧ x < y} ∈ {y | y ∈ B ∧ x < y} := by
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne
      (show sInf {y | y ∈ B ∧ x < y} < sInf {y | y ∈ B ∧ x < y} + γ by linarith [h.pos])
    have hsle := csInf_le hbdd hs
    rcases hsle.eq_or_lt with heq | hlt
    · rw [heq]
      exact hs
    · obtain ⟨s', hs', hss'⟩ := exists_lt_of_csInf_lt hne hlt
      have hs'le := csInf_le hbdd hs'
      have := h.gap s' hs'.1 s hs.1 hss'
      linarith
  exact ⟨_, hmem.1, hmem.2, fun y hy hxy => csInf_le hbdd ⟨hy, hxy⟩⟩

/-- Every parameter lies in a gap between two consecutive break points. -/
theorem exists_gap (h : IsBreakSet B γ) (x : ℝ) : ∃ a b, IsGap B a b ∧ a ≤ x ∧ x < b := by
  obtain ⟨a, ha, hax, hamax⟩ := h.exists_prev x
  obtain ⟨b, hb, hxb, hbmin⟩ := h.exists_next x
  refine ⟨a, b, ⟨ha, hb, lt_of_le_of_lt hax hxb, ?_⟩, hax, hxb⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy hyB
  rcases le_or_gt y x with hyx | hxy
  · linarith [hamax y hyB hyx, hy.1]
  · linarith [hbmin y hyB hxy, hy.2]

/-- An interval whose interior contains no break point lies in the closure of one gap. -/
theorem exists_gap_of_inter_eq_empty (h : IsBreakSet B γ) {a b : ℝ}
    (hfree : Set.Ioo a b ∩ B = ∅) : ∃ a₀ b₀, IsGap B a₀ b₀ ∧ a₀ ≤ a ∧ b ≤ b₀ := by
  obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := h.exists_gap a
  refine ⟨a₀, b₀, hg, ha₀, ?_⟩
  by_contra hcon
  push Not at hcon
  have hmem : b₀ ∈ Set.Ioo a b ∩ B := ⟨⟨hb₀, hcon⟩, hg.2.1⟩
  rw [hfree] at hmem
  exact hmem

/-- The separation of a set of break points may be decreased. -/
theorem mono (h : IsBreakSet B γ) {γ' : ℝ} (hγ' : 0 < γ') (hle : γ' ≤ γ) : IsBreakSet B γ' :=
  ⟨hγ', h.nonempty, h.add_mem, h.sub_mem,
    fun b hb b' hb' hbb' => hle.trans (h.gap b hb b' hb' hbb')⟩

end IsBreakSet

namespace IsGap

variable {B : Set ℝ} {γ : ℝ} {a b c d : ℝ}

/-- No break point lies strictly inside a gap. -/
theorem notMem (h : IsGap B a b) {y : ℝ} (hy : y ∈ B) (hay : a < y) (hyb : y < b) : False := by
  have hmem : y ∈ Set.Ioo a b ∩ B := ⟨⟨hay, hyb⟩, hy⟩
  rw [h.2.2.2] at hmem
  exact hmem

/-- A gap is at least as long as the separation of the break points. -/
theorem gap_le (h : IsGap B a b) (hB : IsBreakSet B γ) : γ ≤ b - a :=
  hB.gap a h.1 b h.2.1 h.2.2.1

/-- A gap is not longer than the period. -/
theorem le_two_pi (h : IsGap B a b) (hB : IsBreakSet B γ) : b ≤ a + 2 * Real.pi := by
  by_contra hcon
  push Not at hcon
  exact h.notMem (hB.add_mem a h.1) (by linarith [Real.two_pi_pos]) hcon

/-- The shift of a gap by a multiple of the period is a gap. -/
theorem shift (h : IsGap B a b) (hB : IsBreakSet B γ) (m : ℤ) :
    IsGap B (a + m * (2 * Real.pi)) (b + m * (2 * Real.pi)) := by
  refine ⟨hB.add_int_mul_mem h.1 m, hB.add_int_mul_mem h.2.1 m, by linarith [h.2.2.1], ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy hyB
  have hy' : y + ((-m : ℤ) : ℝ) * (2 * Real.pi) ∈ B := hB.add_int_mul_mem hyB (-m)
  push_cast at hy'
  exact h.notMem hy' (by linarith [hy.1]) (by linarith [hy.2])

/-- Two gaps with the same left end are equal. -/
theorem eq_of_left (h₁ : IsGap B a b) (h₂ : IsGap B a d) : b = d := by
  rcases lt_trichotomy b d with hlt | heq | hgt
  · exact (h₂.notMem h₁.2.1 h₁.2.2.1 hlt).elim
  · exact heq
  · exact (h₁.notMem h₂.2.1 h₂.2.2.1 hgt).elim

/-- Two gaps with the same right end are equal. -/
theorem eq_of_right (h₁ : IsGap B a b) (h₂ : IsGap B c b) : a = c := by
  rcases lt_trichotomy a c with hlt | heq | hgt
  · exact (h₁.notMem h₂.1 hlt h₂.2.2.1).elim
  · exact heq
  · exact (h₂.notMem h₁.1 hgt h₁.2.2.1).elim

/-- Two closed gaps that have a point in common are equal, or the point is the common end point
of the two gaps. -/
theorem eq_or_eq (h₁ : IsGap B a b) (h₂ : IsGap B c d) {s : ℝ} (hs₁ : s ∈ Set.Icc a b)
    (hs₂ : s ∈ Set.Icc c d) : (a = c ∧ b = d) ∨ (s = b ∧ s = c) ∨ (s = a ∧ s = d) := by
  rcases lt_trichotomy a c with hlt | heq | hgt
  · -- `c` is a break point after `a`, so not before `b`
    have hbc : b ≤ c := by
      by_contra hcon
      push Not at hcon
      exact h₁.notMem h₂.1 hlt hcon
    exact Or.inr (Or.inl ⟨le_antisymm hs₁.2 (hbc.trans hs₂.1), le_antisymm (hs₁.2.trans hbc) hs₂.1⟩)
  · subst heq
    exact Or.inl ⟨rfl, h₁.eq_of_left h₂⟩
  · have hda : d ≤ a := by
      by_contra hcon
      push Not at hcon
      exact h₂.notMem h₁.1 hgt hcon
    exact Or.inr (Or.inr ⟨le_antisymm (hs₂.2.trans hda) hs₁.1, le_antisymm hs₂.2 (hda.trans hs₁.1)⟩)

/-- Two gaps that have an interior point in common are equal. -/
theorem eq_of_mem_Ioo (h₁ : IsGap B a b) (h₂ : IsGap B c d) {s : ℝ} (hs₁ : s ∈ Set.Ioo a b)
    (hs₂ : s ∈ Set.Ioo c d) : a = c ∧ b = d := by
  rcases h₁.eq_or_eq h₂ ⟨hs₁.1.le, hs₁.2.le⟩ ⟨hs₂.1.le, hs₂.2.le⟩ with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h hs₁.2.ne
  · exact absurd h hs₁.1.ne'

end IsGap

end Knot

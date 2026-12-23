/-
The rows of consecutive steps and of a last step with the twisted curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJumps

/-!
# The rows of the steps

Left of the descent the strand `j` of the step `p` is within `p K` above its slot at the base
`b - p ξ`; at the height `-1 / 4` the strand `j + q + p` is within `p ζ` of the slot `j` moved by
a half turn; the twisted curve with `a` left turns is on these values exactly, with `a q` for
`p`.  So two consecutive steps, and the last step with the twisted curve, have a row in the slots
above the longitude and, with no wiggle, one above the opposite radius.

## Main results

* `KnotFloer.SurgeryFormula.stepLevel_sub_slot_left`, `stepLevel_sub_slot_middle`,
  `twistLevel_sub_slot_left`, `twistLevel_sub_slot_middle`: the values.
* `KnotFloer.SurgeryFormula.isStepRow_steps_left`, `isStepRow_steps_middle`,
  `isStepRow_last_left`, `isStepRow_last_middle`: the rows.
* `KnotFloer.SurgeryFormula.IsStepRow.radius_notMem_gap`: the radius is in no gap of a row.
-/

open Set Real
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {q : ℕ} {n : ℤ} {m a : ℕ} {ε b b₁ ξ ζ K η s₀ B : ℝ} {e κ : ℤ → ℝ} {p : ℕ} {j : ℤ}
  {θ : ℝ}

/-- Left of the descent a strand is a little above its slot. -/
theorem stepLevel_sub_slot_left (hκ : ∀ i, κ i ∈ Icc 0 K) (h : θ ≤ -(1 / 2)) :
    stepLevel q n m ε b ξ e κ p j θ - slotLevel q ε j ∈
      Icc (b - p * ξ) (b - p * ξ + p * K) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB := stepBump_mem θ
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hκ j).2 hp) hB.2 hB.1
    (mul_nonneg hp ((hκ j).1.trans (hκ j).2))
  have h2 := mul_nonneg (mul_nonneg hp (hκ j).1) hB.1
  rw [stepLevel_of_le h]
  constructor <;> linarith

/-- In the middle the strand `j + q + p` is near the slot `j` moved by a half turn. -/
theorem stepLevel_sub_slot_middle (hq : 0 < q) (he : ∀ i, |e i| ≤ ζ) :
    stepLevel q n m ε b ξ e κ p (j + (q + p)) (-(1 / 4)) - slotLevel q ε j ∈
      Icc (b + π - p * ξ - p * ζ) (b + π - p * ξ + p * ζ) := by
  have h := abs_le.1 (he (j + 1 * q))
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 := mul_le_mul_of_nonneg_left h.1 hp
  have h2 := mul_le_mul_of_nonneg_left h.2 hp
  rw [stepLevel_middle ⟨le_rfl, by norm_num⟩, stepPlateau,
    show j + ((q : ℤ) + p) - p = j + 1 * q by ring, slotLevel_add_mul hq]
  push_cast
  constructor <;> linarith

/-- The twisted curve is in its slots left of the descent. -/
theorem twistLevel_sub_slot_left (h : θ ≤ -(1 / 2)) :
    twistLevel q n m a ε b₁ j θ - slotLevel q ε j = b₁ := by
  rw [twistLevel, turnLevel_of_le (by linarith), twistDescent_of_le h]
  ring

/-- In the middle it is in the slots moved by a half turn. -/
theorem twistLevel_sub_slot_middle (hq : 0 < q) :
    twistLevel q n m a ε b₁ (j + (q + (a * q : ℕ))) (-(1 / 4)) - slotLevel q ε j = b₁ + π := by
  rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_middle ⟨le_rfl, by norm_num⟩,
    show j + ((q : ℤ) + ((a * q : ℕ) : ℤ)) = j + ((a : ℤ) + 1) * q by push_cast; ring,
    slotLevel_add_mul hq]
  push_cast
  ring

section Steps

variable (hε : 0 < ε) (hξ : 0 ≤ ξ)

include hε hξ

/-- **Two consecutive steps left of the descent.** -/
theorem isStepRow_steps_left (hκ : ∀ i, κ i ∈ Icc 0 K) (hK : (p + 1) * K + ξ < ε)
    (h₀ : s₀ < b - (p + 1) * ξ) (h₁ : b - (p + 1) * ξ + ε * q < s₀ + η)
    (h₂ : b - (p + 1) * ξ + ε * q < s₀ + 2 * π) (hθ : θ ≤ -(1 / 2)) :
    IsStepRow q ε η s₀ (stepLevel q n m ε b ξ e κ (p + 1)) (stepLevel q n m ε b ξ e κ p) 0 0 s₀
      (b - (p + 1) * ξ) θ where
  radius := ⟨0, by simp⟩
  width := hε
  lt := h₀
  lt_gap := h₁
  lt_turn := h₂
  cell' i := by
    have := stepLevel_sub_slot_left (q := q) (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (e := e)
      (p := p + 1) (j := i) hκ hθ
    rw [add_zero]
    push_cast at this
    exact ⟨this.1, by linarith [this.2]⟩
  cell i := by
    have := stepLevel_sub_slot_left (q := q) (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (e := e)
      (p := p) (j := i) hκ hθ
    have hK0 := (hκ 0).1.trans (hκ 0).2
    rw [add_zero]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Two consecutive steps in the middle.** -/
theorem isStepRow_steps_middle (hq : 0 < q) (he : ∀ i, |e i| ≤ ζ) (hζ : 2 * (p + 1) * ζ < ε)
    (hp : (2 * p + 1) * ζ + ξ < ε) (h₀ : s₀ + π < b + π - (p + 1) * ξ - (p + 1) * ζ)
    (h₁ : b + π - (p + 1) * ξ - (p + 1) * ζ + ε * q < s₀ + π + η)
    (h₂ : b + π - (p + 1) * ξ - (p + 1) * ζ + ε * q < s₀ + π + 2 * π) :
    IsStepRow q ε η s₀ (stepLevel q n m ε b ξ e κ (p + 1)) (stepLevel q n m ε b ξ e κ p)
      (((q + p : ℕ) : ℤ) + 1) (q + p : ℕ) (s₀ + π) (b + π - (p + 1) * ξ - (p + 1) * ζ)
      (-(1 / 4)) where
  radius := ⟨1, by simp⟩
  width := hε
  lt := h₀
  lt_gap := h₁
  lt_turn := h₂
  cell' i := by
    have := stepLevel_sub_slot_middle (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (κ := κ)
      (p := p + 1) (j := i) hq he
    rw [show i + (((q + p : ℕ) : ℤ) + 1) = i + ((q : ℤ) + (p + 1 : ℕ)) by push_cast; ring]
    push_cast at this ⊢
    exact ⟨this.1, by linarith [this.2]⟩
  cell i := by
    have := stepLevel_sub_slot_middle (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (κ := κ)
      (p := p) (j := i) hq he
    have hζ0 := (abs_nonneg _).trans (he 0)
    rw [show i + ((q + p : ℕ) : ℤ) = i + ((q : ℤ) + p) by push_cast; ring]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Steps

section Last

variable (hε : 0 < ε)

include hε

/-- **The last step and a twisted curve left of the descent.** -/
theorem isStepRow_last_left (hκ : ∀ i, κ i ∈ Icc 0 K) (hb₁ : b₁ ∈ Ico B (B + ε))
    (hlo : B ≤ b - p * ξ) (hhi : b - p * ξ + p * K < B + ε) (h₀ : s₀ < B)
    (h₁ : B + ε * q < s₀ + η) (h₂ : B + ε * q < s₀ + 2 * π) (hθ : θ ≤ -(1 / 2)) :
    IsStepRow q ε η s₀ (twistLevel q n m a ε b₁) (stepLevel q n m ε b ξ e κ p) 0 0 s₀ B θ where
  radius := ⟨0, by simp⟩
  width := hε
  lt := h₀
  lt_gap := h₁
  lt_turn := h₂
  cell' i := by rwa [add_zero, twistLevel_sub_slot_left hθ]
  cell i := by
    have := stepLevel_sub_slot_left (q := q) (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (e := e)
      (p := p) (j := i) hκ hθ
    rw [add_zero]
    exact ⟨hlo.trans this.1, this.2.trans_lt hhi⟩

/-- **The last step and a twisted curve in the middle.** -/
theorem isStepRow_last_middle (hq : 0 < q) (he : ∀ i, |e i| ≤ ζ) (hp : p = a * q)
    (hb₁ : b₁ + π ∈ Ico B (B + ε)) (hlo : B ≤ b + π - p * ξ - p * ζ)
    (hhi : b + π - p * ξ + p * ζ < B + ε) (h₀ : s₀ + π < B) (h₁ : B + ε * q < s₀ + π + η)
    (h₂ : B + ε * q < s₀ + π + 2 * π) :
    IsStepRow q ε η s₀ (twistLevel q n m a ε b₁) (stepLevel q n m ε b ξ e κ p)
      (((q + p : ℕ) : ℤ) + 0) (q + p : ℕ) (s₀ + π) B (-(1 / 4)) where
  radius := ⟨1, by simp⟩
  width := hε
  lt := h₀
  lt_gap := h₁
  lt_turn := h₂
  cell' i := by
    rwa [show i + (((q + p : ℕ) : ℤ) + 0) = i + ((q : ℤ) + ((a * q : ℕ) : ℤ)) by
      rw [hp]; push_cast; ring, twistLevel_sub_slot_middle hq]
  cell i := by
    have := stepLevel_sub_slot_middle (n := n) (m := m) (ε := ε) (b := b) (ξ := ξ) (κ := κ)
      (p := p) (j := i) hq he
    rw [show i + ((q + p : ℕ) : ℤ) = i + ((q : ℤ) + p) by push_cast; ring]
    exact ⟨hlo.trans this.1, this.2.trans_lt hhi⟩

end Last

/-- **A row above the radius** keeps every copy of it out of the gap of two strands of one
slot. -/
theorem IsStepRow.radius_notMem_gap {L' L : ℤ → ℝ → ℝ} {c' c d : ℤ} {A : ℝ}
    (R : IsStepRow q ε η s₀ L' L c' c A B θ) (hd : c' = c + d) (hq : 0 < q) (hA : s₀ ≤ A)
    (hB : B + ε * q ≤ s₀ + 2 * π) (i k : ℤ) :
    s₀ + k * (2 * π) ∉ uIcc (L' (i + d) θ) (L i θ) := by
  intro hmem
  have hs := slotLevel_add_mul hq ε (i - c) (-k)
  push_cast at hs
  have m1 := R.cell' (i - c)
  have m2 := R.cell (i - c)
  rw [hd, show i - c + (c + d) = i + d by ring, mem_Ico] at m1
  rw [sub_add_cancel, mem_Ico] at m2
  obtain ⟨b', -, a', -⟩ := slot_cases hq R.width (B := B) (j := i - c + -k * q)
    (y := L' (i + d) θ - k * (2 * π)) ⟨by linarith, by linarith⟩
  obtain ⟨b, -, a, -⟩ := slot_cases hq R.width (B := B) (j := i - c + -k * q)
    (y := L i θ - k * (2 * π)) ⟨by linarith, by linarith⟩
  rcases lt_or_ge (i - c + -k * q) 0 with hj | hj <;> rcases mem_uIcc.1 hmem with h | h
  · linarith [b hj, h.2]
  · linarith [b' hj, h.2]
  · linarith [a' hj, R.lt, h.1]
  · linarith [a hj, R.lt, h.1]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

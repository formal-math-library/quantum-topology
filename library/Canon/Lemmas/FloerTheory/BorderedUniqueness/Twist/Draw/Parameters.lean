/-
The curves of a fingered twisted collar in the coordinates of the collar.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The picture in a straight collar

The crossings on the loop are at the heights `θ 1 < … < θ n` of a period `[0, 1]`.  A shear that
turns once over `1/4 ≤ y ≤ 1/2` sends the second loop to the copy `t = turned y`.  The loop, raised
to the height `top` near `root`, becomes a finger with the sides `farT` and `nearT` and its tip
about `tip + 1`, between the fibres `θ R` and `θ (R + 1)` of the next period.  All sets here are
invariant under integral shifts of the first coordinate.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots`: the heights.
* `FloerTheory.BorderedUniqueness.FingerDrawing.lowerCurves`: the loops after the twist.
* `FloerTheory.BorderedUniqueness.FingerDrawing.fibres`: the upper circles.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.margins`: the parameters are separated.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.mem_Icc_of_mem_raisedFinger`: the extent of
  the finger.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- Heights of `n` crossings within a period, the finger to pass the first `R`. -/
structure IsKnots (n R : ℕ) (θ : ℕ → ℝ) : Prop where
  /-- The heights increase. -/
  strictMonoOn : StrictMonoOn θ (Iic (n + 1))
  /-- The period starts at zero. -/
  zero : θ 0 = 0
  /-- The period ends at one. -/
  succ_last : θ (n + 1) = 1
  /-- The finger passes some of the crossings. -/
  le : R ≤ n

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The middle of the foot of the finger. -/
def root : ℝ := (θ n + 1) / 2

/-- The middle of the tip of the finger, less a period. -/
def tip : ℝ := (θ R + min (θ (R + 1)) (root n θ)) / 2

/-- A quarter of the width of the foot. -/
def width : ℝ := min (root n θ - θ n) (min (θ (R + 1)) (root n θ) - tip n R θ) / 8

/-- The height of the tip. -/
def top : ℝ := (2 + tip n R θ - root n θ) / 4

/-- How fast the sides of the finger approach each other. -/
def lean : ℝ := width n R θ / top n R θ

/-- The turns made by the shear below the height `y`. -/
def turned (y : ℝ) : ℝ := max 0 (min 1 (4 * y - 1))

/-- The far side of the finger, as a function of the height. -/
def farT (y : ℝ) : ℝ := root n θ - 2 * width n R θ + lean n R θ * y + turned y

/-- The near side of the finger, as a function of the height. -/
def nearT (y : ℝ) : ℝ := root n θ + 2 * width n R θ - lean n R θ * y + turned y

/-- The height of the copy over `t`. -/
def copyH (t : ℝ) : ℝ := (t + 1) / 4

/-- The height of the far side over `t + 1`. -/
def farH (t : ℝ) : ℝ := (t + 2 - root n θ + 2 * width n R θ) / (4 + lean n R θ)

/-- The height of the near side over `t + 1`. -/
def nearH (t : ℝ) : ℝ := (t + 2 - root n θ - 2 * width n R θ) / (4 - lean n R θ)

/-- The finger, lifted to the plane. -/
def raisedFinger : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ top n R θ ∧ (p.1 = farT n R θ p.2 ∨ p.1 = nearT n R θ p.2)} ∪
    {p | p.2 = top n R θ ∧ farT n R θ p.2 ≤ p.1 ∧ p.1 ≤ nearT n R θ p.2}

/-- The loops after the twist: what is left of the first, the second, and the finger. -/
def lowerCurves : Set (ℝ × ℝ) :=
  {p | ∃ i : ℤ,
    p.2 = 0 ∧ root n θ + 2 * width n R θ ≤ p.1 + i ∧ p.1 + i ≤ 1 + root n θ - 2 * width n R θ ∨
      p.1 + i = turned p.2 ∨ (p.1 + i, p.2) ∈ raisedFinger n R θ}

/-- The upper circles. -/
def fibres : Set (ℝ × ℝ) :=
  {p | ∃ (i : ℤ) (k : ℕ), 1 ≤ k ∧ k ≤ n ∧ p.1 + i = θ k}

variable {n R θ}

theorem turned_nonneg (y : ℝ) : 0 ≤ turned y := le_max_left _ _

theorem turned_le_one (y : ℝ) : turned y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem turned_of_le {y : ℝ} (h : y ≤ 1 / 4) : turned y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem turned_of_ge {y : ℝ} (h : 1 / 2 ≤ y) : turned y = 1 := by
  rw [turned, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem turned_of_mem {y : ℝ} (h : y ∈ Icc (1 / 4 : ℝ) (1 / 2)) : turned y = 4 * y - 1 := by
  rw [turned, min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]

theorem monotone_turned : Monotone turned := fun _ _ h => by
  unfold turned
  gcongr

@[fun_prop]
theorem continuous_turned : Continuous turned := by
  unfold turned
  fun_prop

@[fun_prop]
theorem continuous_farT : Continuous (farT n R θ) := by
  unfold farT
  fun_prop

@[fun_prop]
theorem continuous_nearT : Continuous (nearT n R θ) := by
  unfold nearT
  fun_prop

@[fun_prop]
theorem continuous_copyH : Continuous copyH := by
  unfold copyH
  fun_prop

@[fun_prop]
theorem continuous_farH : Continuous (farH n R θ) := by
  unfold farH
  fun_prop

@[fun_prop]
theorem continuous_nearH : Continuous (nearH n R θ) := by
  unfold nearH
  fun_prop

/-- The copy over `t` in the first period is at the height `copyH t`. -/
theorem turned_eq_iff {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : turned y = t ↔ y = copyH t := by
  unfold copyH
  constructor
  · intro h
    rcases le_total y (1 / 4) with h1 | h1
    · linarith [turned_of_le h1, ht.1]
    rcases le_total (1 / 2) y with h2 | h2
    · linarith [turned_of_ge h2, ht.2]
    linarith [turned_of_mem ⟨h1, h2⟩]
  · intro h
    rw [turned_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩, h]
    ring

/-- Left of the copy is above it. -/
theorem lt_turned_iff {t y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t < turned y ↔ copyH t < y := by
  unfold copyH
  rcases le_total y (1 / 4) with h1 | h1
  · rw [turned_of_le h1]
    constructor <;> intro h <;> linarith [ht.1]
  rcases le_total (1 / 2) y with h2 | h2
  · rw [turned_of_ge h2]
    exact iff_of_true ht.2 (by linarith [ht.2])
  rw [turned_of_mem ⟨h1, h2⟩]
  constructor <;> intro h <;> linarith

namespace IsKnots

variable (h : IsKnots n R θ)
include h

theorem apply_le {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n + 1) : θ j ≤ θ k :=
  h.strictMonoOn.monotoneOn (mem_Iic.2 (hjk.trans hk)) (mem_Iic.2 hk) hjk

theorem apply_lt {j k : ℕ} (hjk : j < k) (hk : k ≤ n + 1) : θ j < θ k :=
  h.strictMonoOn (mem_Iic.2 (hjk.le.trans hk)) (mem_Iic.2 hk) hjk

theorem mem_Icc {k : ℕ} (hk : k ≤ n + 1) : θ k ∈ Icc (0 : ℝ) 1 :=
  ⟨h.zero ▸ h.apply_le (Nat.zero_le k) hk, h.succ_last ▸ h.apply_le hk le_rfl⟩

/-- The inequalities between the parameters. -/
theorem margins : 0 < width n R θ ∧ θ n + 8 * width n R θ ≤ root n θ ∧
    root n θ + 8 * width n R θ ≤ 1 ∧ θ R + 8 * width n R θ ≤ tip n R θ ∧
    tip n R θ + 8 * width n R θ ≤ θ (R + 1) ∧ tip n R θ + 8 * width n R θ ≤ root n θ ∧
    0 ≤ θ n ∧ 0 ≤ θ R ∧ θ R ≤ θ n ∧ θ (R + 1) ≤ 1 := by
  have hn : θ n < 1 := h.succ_last ▸ h.apply_lt (Nat.lt_succ_self n) le_rfl
  have h0 := (h.mem_Icc (Nat.le_succ n)).1
  have hR0 := (h.mem_Icc (h.le.trans (Nat.le_succ n))).1
  have hRn := h.apply_le h.le (Nat.le_succ n)
  have hR : θ R < θ (R + 1) := h.apply_lt (Nat.lt_succ_self R) (Nat.succ_le_succ h.le)
  have hR1 := (h.mem_Icc (Nat.succ_le_succ h.le)).2
  unfold width tip root
  set m := min (θ (R + 1)) ((θ n + 1) / 2)
  have hm : θ R < m := lt_min hR (by linarith)
  have hm1 : m ≤ θ (R + 1) := min_le_left _ _
  have hm2 : m ≤ (θ n + 1) / 2 := min_le_right _ _
  set v := min ((θ n + 1) / 2 - θ n) (m - (θ R + m) / 2)
  have hv : 0 < v := lt_min (by linarith) (by linarith)
  have hv1 : v ≤ (θ n + 1) / 2 - θ n := min_le_left _ _
  have hv2 : v ≤ m - (θ R + m) / 2 := min_le_right _ _
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, h0, hR0, hRn, hR1⟩ <;> linarith

/-- The tip is raised between the heights `1/4` and `1/2`. -/
theorem top_mem : top n R θ ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h.margins
  constructor <;> unfold top <;> linarith

theorem lean_pos : 0 < lean n R θ :=
  div_pos h.margins.1 (by linarith [h.top_mem.1])

theorem lean_le : lean n R θ ≤ 4 * width n R θ := by
  rw [lean, div_le_iff₀ (by linarith [h.top_mem.1])]
  nlinarith [h.top_mem.1, h.margins.1]

theorem lean_mul_top : lean n R θ * top n R θ = width n R θ :=
  div_mul_cancel₀ _ (by linarith [h.top_mem.1])

theorem farT_top : farT n R θ (top n R θ) = 1 + tip n R θ - width n R θ := by
  rw [farT, h.lean_mul_top, turned_of_mem ⟨h.top_mem.1.le, h.top_mem.2.le⟩, top]
  ring

theorem nearT_top : nearT n R θ (top n R θ) = 1 + tip n R θ + width n R θ := by
  rw [nearT, h.lean_mul_top, turned_of_mem ⟨h.top_mem.1.le, h.top_mem.2.le⟩, top]
  ring

theorem strictMono_farT : StrictMono (farT n R θ) := fun y z hyz => by
  have := mul_lt_mul_of_pos_left hyz h.lean_pos
  have := monotone_turned hyz.le
  unfold farT
  linarith

/-- Within the finger the far side is to the left of the near one. -/
theorem farT_lt_nearT {y : ℝ} (hy : y ≤ top n R θ) : farT n R θ y < nearT n R θ y := by
  have := mul_le_mul_of_nonneg_left hy h.lean_pos.le
  have := h.lean_mul_top
  have := h.margins.1
  unfold farT nearT
  linarith

/-- The far side is to the right of the copy and of the last fibre. -/
theorem lt_farT {y : ℝ} (hy : 0 ≤ y) :
    turned y < farT n R θ y ∧ θ n < farT n R θ y := by
  obtain ⟨hw, h1, -, -, -, -, h6, -⟩ := h.margins
  have := mul_nonneg h.lean_pos.le hy
  have := turned_nonneg y
  constructor <;> unfold farT <;> linarith

/-- The near side is to the left of the next copy. -/
theorem nearT_lt {y : ℝ} (hy : 0 ≤ y) : nearT n R θ y < 1 + turned y := by
  obtain ⟨hw, -, h2, -⟩ := h.margins
  have := mul_nonneg h.lean_pos.le hy
  unfold nearT
  linarith

/-- The extent of the finger. -/
theorem mem_Icc_of_mem_raisedFinger {p : ℝ × ℝ} (hp : p ∈ raisedFinger n R θ) :
    p.1 ∈ Icc (root n θ - 2 * width n R θ) (1 + tip n R θ + width n R θ) ∧
      p.2 ∈ Icc 0 (top n R θ) := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h.margins
  have key : ∀ y ∈ Icc (0 : ℝ) (top n R θ),
      root n θ - 2 * width n R θ ≤ farT n R θ y ∧ farT n R θ y ≤ nearT n R θ y ∧
        nearT n R θ y ≤ 1 + tip n R θ + width n R θ := by
    intro y hy
    refine ⟨?_, (h.farT_lt_nearT hy.2).le, ?_⟩
    · have := mul_nonneg h.lean_pos.le hy.1
      have := turned_nonneg y
      unfold farT
      linarith
    · rw [← h.nearT_top]
      unfold nearT
      rcases le_total y (1 / 4) with hy' | hy'
      · rw [turned_of_le hy', turned_of_mem ⟨h.top_mem.1.le, h.top_mem.2.le⟩, h.lean_mul_top]
        have := mul_nonneg h.lean_pos.le hy.1
        unfold top
        linarith
      · rw [turned_of_mem ⟨hy', hy.2.trans h.top_mem.2.le⟩,
          turned_of_mem ⟨h.top_mem.1.le, h.top_mem.2.le⟩]
        nlinarith [h.lean_le, hy.2, hw]
  rcases hp with ⟨h0, hy, e⟩ | ⟨e, hl, hr⟩
  · obtain ⟨k1, k2, k3⟩ := key p.2 ⟨h0, hy⟩
    refine ⟨?_, h0, hy⟩
    rcases e with e | e <;> rw [e] <;> constructor <;> linarith
  · have ht : p.2 ∈ Icc 0 (top n R θ) := ⟨by rw [e]; linarith [h.top_mem.1], e.le⟩
    obtain ⟨k1, k2, k3⟩ := key p.2 ht
    exact ⟨⟨k1.trans hl, hr.trans k3⟩, ht⟩

/-- The copy is below the near side, which is below the far one. -/
theorem copyH_lt_nearH_lt_farH {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    copyH t < nearH n R θ t ∧ nearH n R θ t < farH n R θ t := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h.margins
  have hl := h.lean_pos
  have hl' := h.lean_le
  have hpos : 0 < 4 - lean n R θ := by linarith
  constructor
  · rw [copyH, nearH, div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith [ht.1]
  · rw [nearH, farH, div_lt_div_iff₀ hpos (by linarith)]
    have : lean n R θ * (t + 2 - root n θ) < 8 * width n R θ := by
      rw [← h.lean_mul_top]
      have : t + 2 - root n θ < 8 * top n R θ := by
        unfold top
        linarith [ht.2]
      nlinarith
    nlinarith

theorem monotone_farH : Monotone (farH n R θ) := fun s t hst =>
  div_le_div_of_nonneg_right (by linarith) (by linarith [h.lean_pos])

theorem farH_tip : farH n R θ (tip n R θ - width n R θ) = top n R θ := by
  rw [farH, div_eq_iff (by linarith [h.lean_pos]), mul_add, mul_comm (top n R θ) (lean n R θ),
    h.lean_mul_top, top]
  ring

theorem nearH_tip : nearH n R θ (tip n R θ + width n R θ) = top n R θ := by
  have : 0 < 4 - lean n R θ := by linarith [h.lean_le, h.margins.2.2.1, h.margins.2.1,
    h.margins.2.2.2.2.2.2.1]
  rw [nearH, div_eq_iff this.ne', mul_sub, mul_comm (top n R θ) (lean n R θ), h.lean_mul_top, top]
  ring

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end

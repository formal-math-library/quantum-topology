/-
Roses near their junctions.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RoseEmbedded

/-!
# Roses near their junctions

A rose rests only near the junctions of its loops, and it is constant near them as far as its loops
are constant near their ends.

## Main results

* `FurtherProofs.ContactClass.rose_eq_of_abs_sub_lt`: roses of loops that are constant near the
  ends.
* `FurtherProofs.ContactClass.exists_rose_eq`: a rose runs through its loops in one period.
-/

open Set
open scoped Real

namespace FurtherProofs.ContactClass

variable {r : ℝ} {X : Type*} {m : ℕ}

/-- The time is symmetric. -/
theorem restTime_one_sub (u : ℝ) : restTime r (1 - u) = 1 - restTime r u := by
  simp only [restTime, sub_sub_cancel]
  ring

/-- The time is late at the beginning. -/
theorem restTime_le_self (hr : 0 < r) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1 - r) :
    restTime r u ≤ u := by
  have h1 : Real.smoothTransition ((2 * (1 - u) - r) / r) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith))
  rw [restTime, h1, sub_self, mul_zero, add_zero]
  exact mul_le_of_le_one_right h0 (Real.smoothTransition.le_one _)

/-- **Near the junctions a rose is constant** if its loops are constant near their ends. -/
theorem rose_eq_of_abs_sub_lt (hr : 0 < r) {a : ℝ} (ha : a ≤ 1 / 2) (har : r ≤ 1 / 2)
    {F : ZMod m → ℝ → X} {w : X} (hF : ∀ i, ∀ u ∈ Ico 0 a, F i u = w ∧ F i (1 - u) = w) {k : ℤ}
    {x : ℝ} (hx : |m * x / (2 * π) - k| < a) : rose r F x = w := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have key : ∀ u ∈ Ico 0 a, restTime r u ∈ Ico 0 a := fun u hu =>
    ⟨(restTime_mem hr har u).1, (restTime_le_self hr hu.1 (by linarith [hu.2])).trans_lt hu.2⟩
  rcases le_or_gt 0 (m * x / (2 * π) - k) with h3 | h3
  · have h4 : ⌊m * x / (2 * π)⌋ = k := Int.floor_eq_iff.2 ⟨sub_nonneg.1 h3, sub_lt_iff_lt_add'.1
      (h2.trans_le (ha.trans (by norm_num)))⟩
    rw [rose, Int.fract, h4]
    exact (hF _ _ (key _ ⟨h3, h2⟩)).1
  · have h4 : ⌊m * x / (2 * π)⌋ = k - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h5 : m * x / (2 * π) - (k - 1 : ℤ) = 1 - (k - m * x / (2 * π)) := by
      push_cast
      ring
    rw [rose, Int.fract, h4, h5, restTime_one_sub]
    exact (hF _ _ (key _ ⟨sub_nonneg.2 (sub_nonpos.1 h3.le), by linarith⟩)).2

/-- A rose rests only near the junctions. -/
theorem exists_abs_sub_le_of_mem_restSet {x : ℝ} (hx : x ∈ restSet r m) :
    ∃ k : ℤ, |m * x / (2 * π) - k| ≤ r / 2 := by
  have h0 := Int.fract_nonneg (m * x / (2 * π))
  have h1 := Int.fract_lt_one (m * x / (2 * π))
  rcases hx with h | h
  · exact ⟨⌊m * x / (2 * π)⌋, (abs_of_nonneg h0).trans_le h⟩
  · refine ⟨⌊m * x / (2 * π)⌋ + 1, ?_⟩
    rw [Int.fract] at h h1
    rw [abs_le]
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- A rose runs through all points of its loops. -/
theorem exists_rose_eq (hr : 0 < r) (hr' : r ≤ 1 / 2) [NeZero m] (i : ZMod m) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ x ∈ Icc 0 (2 * π), ∀ {X : Type*} {F : ZMod m → ℝ → X} {w : X},
      (∀ i, F i 0 = w) → (∀ i, F i 1 = w) → rose r F x = F i u := by
  obtain ⟨v, hv, rfl⟩ := exists_restTime_eq hr hr' hu
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have h1 : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.val_lt
  refine ⟨2 * π * ((i.val : ℤ) + v) / m, ⟨?_, ?_⟩, fun {X F w} h0 h1 => ?_⟩
  · have := hv.1
    positivity
  · rw [div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by push_cast; exact (add_le_add le_rfl hv.2).trans h1)
        (by positivity)
  · rw [rose_apply hr hr' h0 h1 _ hv]
    simp

end FurtherProofs.ContactClass

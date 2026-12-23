/-
Representatives of the gaps of a periodic set of break points.
-/
import Canon.Lemmas.Knot.Polygon.Breaks
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# Representatives of gaps

A periodic set of break points has finitely many gaps up to the shift by the period, so a
periodic positive quantity of the gaps is bounded below and a periodic quantity is bounded above.
-/

namespace Knot

namespace IsBreakSet

variable {B : Set ℝ} {γ : ℝ}

/-- A bounded interval contains finitely many break points. -/
theorem finite_inter_Icc (h : IsBreakSet B γ) (a b : ℝ) : (B ∩ Set.Icc a b).Finite := by
  refine Set.Finite.of_finite_image (f := fun x : ℝ => ⌊x / γ⌋)
    ((Set.finite_Icc ⌊a / γ⌋ ⌊b / γ⌋).subset ?_) ?_
  · rintro _ ⟨x, ⟨-, hax, hxb⟩, rfl⟩
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right hax h.pos.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right hxb h.pos.le)⟩
  · intro x hx y hy hxy
    have h1 : |x / γ - y / γ| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor hxy
    rw [← sub_div, abs_div, abs_of_pos h.pos, div_lt_one h.pos, abs_lt] at h1
    rcases lt_trichotomy x y with hlt | heq | hgt
    · linarith [h.gap x hx.1 y hy.1 hlt, h1.1]
    · exact heq
    · linarith [h.gap y hy.1 x hx.1 hgt, h1.2]

/-- The gaps that begin in one period form a finite set. -/
theorem finite_gaps (h : IsBreakSet B γ) :
    {p : ℝ × ℝ | IsGap B p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}.Finite := by
  refine ((h.finite_inter_Icc 0 (2 * Real.pi)).prod
    (h.finite_inter_Icc 0 (2 * (2 * Real.pi)))).subset ?_
  rintro ⟨a, b⟩ ⟨hg, ha0, ha1⟩
  exact ⟨⟨hg.1, ha0, ha1⟩, hg.2.1, by linarith [hg.2.2.1], by linarith [hg.le_two_pi h]⟩

/-- Every gap is the shift of one that begins in the interval from `0` to `2π`. -/
theorem exists_shift_mem (h : IsBreakSet B γ) {a b : ℝ} (hg : IsGap B a b) :
    ∃ k : ℤ, IsGap B (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)) ∧
      a + k * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  refine ⟨-toIcoDiv Real.two_pi_pos 0 a, hg.shift h _, ?_⟩
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 a
  rw [zero_add, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at h1
  push_cast
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- A quantity of the gaps that does not change under the shift by the period, and is positive
on every gap satisfying a shift-invariant condition, is bounded below on these gaps by a
positive number. -/
theorem exists_pos_forall_le_gap (h : IsBreakSet B γ) {P : ℝ → ℝ → Prop}
    (hP : ∀ a b (k : ℤ), P a b → P (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)))
    {f : ℝ → ℝ → ℝ} (hf : ∀ a b (k : ℤ), f (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)) = f a b)
    (hpos : ∀ a b, IsGap B a b → P a b → 0 < f a b) :
    ∃ c, 0 < c ∧ ∀ a b, IsGap B a b → P a b → c ≤ f a b := by
  classical
  set S := h.finite_gaps.toFinset.filter (fun p => P p.1 p.2) with hS
  have hSpos : ∀ p ∈ S, 0 < f p.1 p.2 := fun p hp => by
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset] at hp
    exact hpos _ _ hp.1.1 hp.2
  have hmem : ∀ a b, IsGap B a b → P a b → ∃ p ∈ S, f a b = f p.1 p.2 := by
    intro a b hg hab
    obtain ⟨k, hk, hk'⟩ := h.exists_shift_mem hg
    refine ⟨(a + k * (2 * Real.pi), b + k * (2 * Real.pi)), ?_, (hf a b k).symm⟩
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨hk, hk'⟩, hP a b k hab⟩
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun a b hg hab => ?_⟩
    obtain ⟨p, hp, -⟩ := hmem a b hg hab
    simp [he] at hp
  · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p => f p.1 p.2) hne
    refine ⟨_, hSpos p₀ hp₀, fun a b hg hab => ?_⟩
    obtain ⟨p, hp, he⟩ := hmem a b hg hab
    exact he ▸ hmin p hp

/-- A quantity of the gaps that does not change under the shift by the period is bounded
above. -/
theorem exists_forall_gap_le (h : IsBreakSet B γ) {f : ℝ → ℝ → ℝ}
    (hf : ∀ a b (k : ℤ), f (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)) = f a b) :
    ∃ C, 1 ≤ C ∧ ∀ a b, IsGap B a b → f a b ≤ C := by
  obtain ⟨C, hC⟩ := (h.finite_gaps.image fun p : ℝ × ℝ => f p.1 p.2).bddAbove
  refine ⟨max C 1, le_max_right _ _, fun a b hg => le_max_of_le_left (hC ?_)⟩
  obtain ⟨k, hk, hk'⟩ := h.exists_shift_mem hg
  exact ⟨(a + k * (2 * Real.pi), b + k * (2 * Real.pi)), ⟨hk, hk'⟩, hf a b k⟩

end IsBreakSet

end Knot

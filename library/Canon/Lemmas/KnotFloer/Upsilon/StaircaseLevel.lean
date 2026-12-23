/-
Staircases of levels under a line.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Staircases of levels under a line

For `t ≤ 2` the half plane `(t / 2) r - j ≤ λ` meets the translates `S + j` of a finite set of
levels in a staircase `σ j` of steps at least one, so that a weight level of a complex is a sum of
shifts of levels of its filtration.

## Main results

* `KnotFloer.IsUpsilon.exists_staircaseLevels`: the staircase.
-/

namespace KnotFloer.IsUpsilon

/-- **The staircase under a line.**  Levels `σ j` with steps at least one cut out of every
translate `S + j` what lies in the half plane. -/
theorem exists_staircaseLevels (S : Finset ℚ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) (lam : ℝ) :
    ∃ σ : ℕ → ℚ, (∀ j, σ j + 1 ≤ σ (j + 1)) ∧
      ∀ r ∈ S, ∀ j : ℕ, r + j ≤ σ j ↔ t / 2 * ((r : ℝ) + j) - j ≤ lam := by
  classical
  let T : ℕ → Finset ℚ := fun j =>
    (S.filter fun r : ℚ => t / 2 * ((r : ℝ) + j) - j ≤ lam).image fun r => r + j
  let B : ℚ := (insert 0 S).min' (Finset.insert_nonempty _ _) - 1
  let σ : ℕ → ℚ := fun j => j.rec ((insert B (T 0)).max' (Finset.insert_nonempty _ _))
    fun j s => (insert (s + 1) (T (j + 1))).max' (Finset.insert_nonempty _ _)
  refine ⟨σ, fun j => Finset.le_max' _ _ (Finset.mem_insert_self _ _), fun r hr j =>
    ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have key : ∀ (i : ℕ) (r : ℚ), σ i ∈ T i → r + i ≤ σ i →
        t / 2 * ((r : ℝ) + i) - i ≤ lam := fun i r h hr => by
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
      have h1 := (Finset.mem_filter.1 ha).2
      have h2 : (r : ℝ) ≤ a := by exact_mod_cast (show r ≤ a by linarith [hr.trans he.ge])
      have h3 : t / 2 * ((r : ℝ) + i) ≤ t / 2 * ((a : ℝ) + i) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [ht.1])
      linarith
    induction j with
    | zero =>
      rcases Finset.mem_insert.1 ((insert B (T 0)).max'_mem (Finset.insert_nonempty _ _)) with h | h
      · have h1 := Finset.min'_le (insert 0 S) r (Finset.mem_insert_of_mem hr)
        have h2 := hj.trans h.le
        simp only [Nat.cast_zero, add_zero, B] at h2
        linarith
      · exact key 0 r h hj
    | succ j ih =>
      rcases Finset.mem_insert.1
        ((insert (σ j + 1) (T (j + 1))).max'_mem (Finset.insert_nonempty _ _)) with h | h
      · have h1 := hj.trans h.le
        have h2 := ih (by push_cast at h1 ⊢; linarith)
        push_cast at h2 ⊢
        linarith [ht.2]
      · exact key _ r h hj
  · cases j with
    | zero =>
      have h : r + ((0 : ℕ) : ℚ) ∈ T 0 :=
        Finset.mem_image.2 ⟨r, by rw [Finset.mem_filter]; exact ⟨hr, hj⟩, rfl⟩
      exact Finset.le_max' _ _ (Finset.mem_insert_of_mem h)
    | succ j =>
      have h : r + ((j + 1 : ℕ) : ℚ) ∈ T (j + 1) :=
        Finset.mem_image.2 ⟨r, by rw [Finset.mem_filter]; exact ⟨hr, hj⟩, rfl⟩
      exact Finset.le_max' _ _ (Finset.mem_insert_of_mem h)

end KnotFloer.IsUpsilon

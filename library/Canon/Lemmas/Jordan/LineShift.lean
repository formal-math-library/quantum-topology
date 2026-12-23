/-
Increasing bijections of the real line with given values.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# Increasing bijections of the real line with given values

## Main results

* `exists_strictMono_shift`: a bijection which moves only the points above a given interval.
* `exists_strictMono_shift_two`: the same with given values at two points of the interval.
-/

open Set Filter

/-- An increasing bijection of the real line which is the identity below an interval and a shift
above it. -/
theorem exists_strictMono_shift {α β δ : ℝ} (h : α < β) (hδ : α < β + δ) :
    ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧ Function.Surjective u ∧ (∀ t ≤ α, u t = t) ∧
      ∀ t, β ≤ t → u t = t + δ := by
  have hβ : 0 < β - α := sub_pos.2 h
  set κ : ℝ → ℝ := fun t => max 0 (min 1 ((t - α) / (β - α))) with hκ
  have hκc : Continuous κ := by fun_prop
  have hκ0 : ∀ t ≤ α, κ t = 0 := fun t ht => max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le))
  have hκ1 : ∀ t, β ≤ t → κ t = 1 := fun t ht => by
    simp only [hκ]
    rw [min_eq_left ((one_le_div hβ).2 (by linarith)), max_eq_right zero_le_one]
  have hu0 : ∀ t ≤ α, t + δ * κ t = t := fun t ht => by rw [hκ0 t ht, mul_zero, add_zero]
  have hu1 : ∀ t, β ≤ t → t + δ * κ t = t + δ := fun t ht => by rw [hκ1 t ht, mul_one]
  have hc : Continuous fun t => t + δ * κ t := by fun_prop
  refine ⟨fun t => t + δ * κ t, hc, fun s t hst => ?_, hc.surjective ?_ ?_, hu0, hu1⟩
  · have h1 : κ s ≤ κ t := max_le_max le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_right (by linarith) hβ.le))
    have h2 : κ t - κ s ≤ (t - s) / (β - α) := by
      have h3 : (t - α) / (β - α) = (s - α) / (β - α) + (t - s) / (β - α) := by ring
      have h4 : 0 < (t - s) / (β - α) := div_pos (sub_pos.2 hst) hβ
      simp only [hκ, h3]
      generalize (s - α) / (β - α) = x at *
      generalize (t - s) / (β - α) = y at *
      simp only [max_def, min_def]
      split_ifs <;> linarith
    rw [le_div_iff₀ hβ] at h2
    simp only
    by_contra! h3
    rcases h1.eq_or_lt with h4 | h4
    · rw [h4] at h3
      linarith
    · nlinarith [mul_pos (sub_pos.2 h4) (show 0 < β + δ - α by linarith)]
  · exact (tendsto_atTop_add_const_right _ δ tendsto_id).congr' ((eventually_ge_atTop β).mono
      fun t ht => (hu1 t ht).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot α).mono fun t ht => (hu0 t ht).symm)

/-- An increasing bijection of the real line which is the identity below an interval and a shift
above it, and has given values at two points of the interval. -/
theorem exists_strictMono_shift_two {α x y β δ x' y' : ℝ} (hx : α < x) (hxy : x < y) (hy : y < β)
    (hx' : α < x') (hxy' : x' < y') (hy' : y' < β + δ) :
    ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧ Function.Surjective u ∧ (∀ t ≤ α, u t = t) ∧
      (∀ t, β ≤ t → u t = t + δ) ∧ u x = x' ∧ u y = y' := by
  obtain ⟨u, hu, hm, hs, h1, h2⟩ := exists_strictMono_shift (δ := x' - x) hx (by linarith)
  obtain ⟨v, hv, hm', hs', h3, h4⟩ := exists_strictMono_shift (α := x') (β := y + (x' - x))
    (δ := y' - (y + (x' - x))) (by linarith) (by linarith)
  obtain ⟨w, hw, hm'', hs'', h5, h6⟩ := exists_strictMono_shift (α := y')
    (β := β + (y' - y)) (δ := δ - (y' - y)) (by linarith) (by linarith)
  have e1 : u x = x' := by rw [h2 x le_rfl]; ring
  have e2 : u y = y + (x' - x) := h2 y hxy.le
  refine ⟨w ∘ v ∘ u, hw.comp (hv.comp hu), hm''.comp (hm'.comp hm), hs''.comp (hs'.comp hs),
    fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [h1 t ht, h3 t (by linarith), h5 t (by linarith)]
  · simp only [Function.comp_apply]
    rw [h2 t (by linarith), h4 _ (by linarith), h6 _ (by linarith)]
    ring
  · simp only [Function.comp_apply]
    rw [e1, h3 _ le_rfl, h5 _ hxy'.le]
  · simp only [Function.comp_apply]
    rw [e2, h4 _ le_rfl, h5 _ (by linarith)]
    ring

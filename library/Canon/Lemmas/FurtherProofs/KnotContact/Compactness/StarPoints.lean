/-
The punctures of discs that converge to a building of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs

/-!
# Punctures near a building

The punctures of discs that converge to a building of two levels tend to those of the upper disc,
and in the end they are in the order of the building.

## Main results

* `KnotContact.Compactness.TendstoStar.tendsto_puncture`.
* `KnotContact.Compactness.TendstoStar.eventually_lt`.
-/

open Filter Topology

namespace KnotContact.Compactness.TendstoStar

variable {κ κ₁ : Type*} {f : κ → κ₁} {A : Set κ₁} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ}
  {w : ℂ → Phase} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase} {q t s r : ℕ → κ₁ → ℝ}

/-- The half discs between the levels shrink. -/
theorem tendsto_radius_zero (h : TendstoStar f A a u b w b' w' q t s r) (i : κ₁) :
    Tendsto (fun n => r n i) atTop (𝓝 0) := by
  by_cases hi : i ∈ A
  · exact (h.tendsto_radius i hi).1
  · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
    exact tendsto_const_nhds.congr fun n => (h.free j hi n).2.symm

/-- The lower discs shrink. -/
theorem tendsto_size (h : TendstoStar f A a u b w b' w' q t s r) {i : κ₁} (hi : i ∈ A) :
    Tendsto (fun n => t n i) atTop (𝓝 0) :=
  ((h.tendsto_radius i hi).1.div_atTop (h.tendsto_radius i hi).2).congr fun n =>
    div_div_cancel₀ (h.pos n i hi).2.2.ne'

/-- The punctures tend to those of the upper disc. -/
theorem tendsto_puncture (h : TendstoStar f A a u b w b' w' q t s r) (j : κ) :
    Tendsto (fun n => a n j) atTop (𝓝 (b (f j))) := by
  have h1 := h.top.tendsto_point (f j)
  by_cases hj : f j ∈ A
  · have h2 := h1.add ((h.tendsto_size hj).mul ((h.lower _ hj).tendsto_point ⟨j, rfl⟩))
    rw [zero_mul, add_zero] at h2
    refine h2.congr fun n => ?_
    rw [mul_div_cancel₀ _ (h.pos n _ hj).1.ne', add_sub_cancel]
  · exact h1.congr fun n => (h.free j hj n).1

/-- In the end the punctures are in the order of the building. -/
theorem eventually_lt (h : TendstoStar f A a u b w b' w' q t s r) {j k : κ}
    (hjk : b (f j) < b (f k) ∨ f j = f k ∧ b' j < b' k) : ∀ᶠ n in atTop, a n j < a n k := by
  obtain hjk | ⟨hf, hjk⟩ := hjk
  · exact (h.tendsto_puncture j).eventually_lt (h.tendsto_puncture k) hjk
  by_cases hj : f j ∈ A
  · filter_upwards [((h.lower _ hj).tendsto_point ⟨j, rfl⟩).eventually_lt
      ((h.lower _ hj).tendsto_point ⟨k, hf.symm⟩) hjk] with n hn
    exact sub_lt_sub_iff_right _ |>.1 ((div_lt_div_iff_of_pos_right (h.pos n _ hj).1).1 hn)
  · obtain rfl := (h.existsUnique _ hj).unique rfl hf.symm
    exact absurd hjk (lt_irrefl _)

end KnotContact.Compactness.TendstoStar

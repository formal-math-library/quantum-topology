/-
Tent functions around a hair.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Tent functions around a hair

A steep tent function separates a vertical segment from a compact set off it, and its graph crosses
the short segments from the tip of the hair once.

## Main results

* `Jordan.exists_tent`
* `Jordan.exists_tent_crossing`
-/

open Set Complex

namespace Jordan

/-- A compact set which avoids the vertical line over a point down to the depth `D` lies below all
steep tents over this point. -/
theorem exists_tent {R : Set ℂ} (hR : IsCompact R) {x₀ D : ℝ}
    (h : ∀ z ∈ R, z.re = x₀ → z.im < -D) :
    ∃ M₀, ∀ M, M₀ ≤ M → ∀ z ∈ R, z.im < M * |z.re - x₀| - D := by
  have hcov : R ⊆ ⋃ M : ℝ, {z : ℂ | z.im < M * |z.re - x₀| - D} := fun z hz => by
    refine mem_iUnion.2 ?_
    by_cases hx : z.re = x₀
    · exact ⟨0, by simpa using h z hz hx⟩
    · have h1 : 0 < |z.re - x₀| := abs_pos.2 (sub_ne_zero.2 hx)
      refine ⟨(z.im + D + 1) / |z.re - x₀|, ?_⟩
      show z.im < _
      rw [div_mul_cancel₀ _ h1.ne']
      linarith
  obtain ⟨M₀, hM₀⟩ := hR.elim_directed_cover _
    (fun M => isOpen_lt (by fun_prop) (by fun_prop)) hcov
    (directed_of_isDirected_le fun M N hMN z hz => lt_of_lt_of_le
      (show z.im < M * |z.re - x₀| - D from hz) (by gcongr))
  exact ⟨M₀, fun M hM z hz => lt_of_lt_of_le (show z.im < M₀ * |z.re - x₀| - D from hM₀ hz)
    (by gcongr)⟩

/-- A steep tent graph just below the tip `y` of a hair crosses a short segment from `y` once. -/
theorem exists_tent_crossing {y v : ℂ} {μ δ η : ℝ} (hy : y.im = -1) (hδ : 0 < δ)
    (hκ : δ < μ * |v.re| - v.im) (hv : ‖v‖ < 1 / 2) (hη : η ≤ 1 / 2) {g : ℝ → ℝ}
    (hg : ∀ t, g t = min (-η) (μ * |t - y.re| - 1 - δ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (y + t • v).im = g (y + t • v).re ∧
      (∀ z ∈ segment ℝ y (y + v), g z.re ≤ z.im ↔ z ∈ segment ℝ y (y + t • v)) ∧
      ∀ z ∈ segment ℝ y (y + t • v), z ≠ y + t • v → g z.re < z.im := by
  have hκ0 : 0 < μ * |v.re| - v.im := hδ.trans hκ
  have hvim : v.im < 1 / 2 := (le_abs_self _).trans_lt ((abs_im_le_norm v).trans_lt hv)
  obtain ⟨t₀, ht0, ht1, ht⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ t₀ * (μ * |v.re| - v.im) = δ :=
    ⟨_, div_pos hδ hκ0, (div_lt_one hκ0).2 hκ, div_mul_cancel₀ _ hκ0.ne'⟩
  have hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (y + t • v).im < -η := fun t h0 h1 => by
    simp only [add_im, smul_im, smul_eq_mul, hy]
    have h2 : t * v.im ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hvim.le h0
    have h3 : v.im < 1 / 2 := hvim
    rcases le_or_gt v.im 0 with h4 | h4
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 h4]
    · nlinarith [mul_le_mul_of_nonneg_right h1 h4.le]
  have hval : ∀ t : ℝ, 0 ≤ t → μ * |(y + t • v).re - y.re| - 1 - δ =
      (y + t • v).im + (t - t₀) * (μ * |v.re| - v.im) := fun t h0 => by
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, hy, add_sub_cancel_left, abs_mul,
      abs_of_nonneg h0]
    rw [sub_mul, ht]
    ring
  have hle : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → g (y + t • v).re ≤ (y + t • v).im := fun t h0 h1 => by
    rw [hg, hval t h0]
    exact (min_le_right _ _).trans (by nlinarith)
  have hlt : ∀ t : ℝ, 0 ≤ t → t < t₀ → g (y + t • v).re < (y + t • v).im := fun t h0 h1 => by
    rw [hg, hval t h0]
    exact (min_le_right _ _).trans_lt (by nlinarith)
  have hge : ∀ t : ℝ, t₀ ≤ t → t ≤ 1 → (y + t • v).im ≤ g (y + t • v).re := fun t h0 h1 => by
    rw [hg, hval t (ht0.le.trans h0)]
    exact le_min (hlow t (ht0.le.trans h0) h1).le (by nlinarith)
  have hgt : ∀ t : ℝ, t₀ < t → t ≤ 1 → (y + t • v).im < g (y + t • v).re := fun t h0 h1 => by
    rw [hg, hval t (ht0.trans h0).le]
    exact lt_min (hlow t (ht0.trans h0).le h1) (by nlinarith)
  have hseg : ∀ w z : ℂ, z ∈ segment ℝ y (y + w) ↔ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ y + t • w = z :=
    fun w z => by
      rw [segment_eq_image', add_sub_cancel_left]
      rfl
  refine ⟨t₀, ht0, ht1, le_antisymm (hge t₀ le_rfl ht1.le) (hle t₀ ht0.le le_rfl), fun z hz => ?_,
    fun z hz hzq => ?_⟩
  · obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := (hseg v z).1 hz
    rw [hseg]
    constructor
    · intro h2
      have h3 : t ≤ t₀ := not_lt.1 fun h3 => h2.not_gt (hgt t h3 h1)
      exact ⟨t / t₀, ⟨div_nonneg h0 ht0.le, (div_le_one ht0).2 h3⟩, by
        rw [smul_smul, div_mul_cancel₀ _ ht0.ne']⟩
    · rintro ⟨u, ⟨h3, h4⟩, h5⟩
      rw [← h5, smul_smul]
      exact hle _ (mul_nonneg h3 ht0.le) (mul_le_of_le_one_left ht0.le h4)
  · obtain ⟨u, ⟨h3, h4⟩, rfl⟩ := (hseg _ z).1 hz
    rw [smul_smul] at hzq ⊢
    have h5 : u < 1 := h4.lt_of_ne fun h5 => hzq (by rw [h5, one_mul])
    exact hlt _ (mul_nonneg h3 ht0.le) (mul_lt_of_lt_one_left ht0 h5)

end Jordan

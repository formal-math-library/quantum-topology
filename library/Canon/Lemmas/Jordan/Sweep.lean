/-
Pushing a layer under the real axis to a strip of constant width.
-/
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# Sweeping a layer

The layer between the real axis and the graph of a negative function is carried onto the strip
between the heights `-2` and `0`. Vertical lines go to straight segments whose lower ends are
prescribed, and below the graph every point is moved to a prescribed vertical line.

## Main results

* `Jordan.exists_homeomorph_sweep`
-/

open Set

namespace Jordan

variable {f g : ℝ → ℝ}

/-- A mean of the identity and an increasing bijection takes every value. -/
theorem exists_mean_eq (hf : Continuous f) (hs : Function.Surjective f) (hm : StrictMono f) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (X : ℝ) : ∃ x, (1 - t) * x + t * f x = X := by
  obtain ⟨u, rfl⟩ := hs X
  have hc : Continuous fun x => (1 - t) * x + t * f x := by fun_prop
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (min_le_max (a := f u) (b := u)) hc.continuousOn
    (show f u ∈ Icc _ _ by
      constructor
      · have h2 := hm.monotone (min_le_right (f u) u)
        nlinarith [min_le_left (f u) u]
      · have h2 := hm.monotone (le_max_right (f u) u)
        nlinarith [le_max_left (f u) u])
  exact ⟨x, hx⟩

/-- **Sweeping a layer.** -/
theorem exists_homeomorph_sweep (hg : Continuous g) (hg0 : ∀ x, g x < 0) (hf : Continuous f)
    (hm : StrictMono f) (hs : Function.Surjective f) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → Φ z = z) ∧
      (∀ x t, 0 ≤ t → t ≤ 1 → Φ ⟨x, t * g x⟩ = ⟨(1 - t) * x + t * f x, -2 * t⟩) ∧
      ∀ x y, y ≤ 0 → Φ ⟨x, g x + y⟩ = ⟨f x, y - 2⟩ := by
  set T : ℂ → ℝ := fun z => max 0 (min 1 (z.im / g z.re))
  set k : ℂ → ℂ := fun z => ⟨(1 - T z) * z.re + T z * f z.re,
    max z.im 0 - 2 * T z + min 0 (z.im - g z.re)⟩ with hk
  have hT : Continuous T := by
    refine continuous_const.max (continuous_const.min ?_)
    exact Complex.continuous_im.div (hg.comp Complex.continuous_re) fun z => (hg0 _).ne
  have hkc : Continuous k := by
    have h1 : Continuous fun z : ℂ => (1 - T z) * z.re + T z * f z.re := by fun_prop
    have h2 : Continuous fun z : ℂ => max z.im 0 - 2 * T z + min 0 (z.im - g z.re) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
  have hup : ∀ z, 0 ≤ z.im → k z = z := fun z hz => by
    have h1 : T z = 0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonneg_of_nonpos hz (hg0 _).le))
    refine Complex.ext ?_ ?_
    · simp [hk, h1]
    · simp only [hk, h1]
      rw [max_eq_left hz, min_eq_left (by linarith [hg0 z.re])]
      ring
  have hmid : ∀ x t, 0 ≤ t → t ≤ 1 → k ⟨x, t * g x⟩ = ⟨(1 - t) * x + t * f x, -2 * t⟩ := by
    intro x t h0 h1
    have h2 : T ⟨x, t * g x⟩ = t := by
      simp only [T]
      rw [mul_div_cancel_right₀ _ (hg0 x).ne, min_eq_right h1, max_eq_right h0]
    refine Complex.ext ?_ ?_
    · simp [hk, h2]
    · simp only [hk, h2]
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos h0 (hg0 x).le), min_eq_left]
      · ring
      · nlinarith [hg0 x]
  have hlow : ∀ x y, y ≤ 0 → k ⟨x, g x + y⟩ = ⟨f x, y - 2⟩ := by
    intro x y hy
    have h2 : T ⟨x, g x + y⟩ = 1 := by
      simp only [T]
      rw [min_eq_left, max_eq_right zero_le_one]
      rw [le_div_iff_of_neg (hg0 x)]
      linarith
    refine Complex.ext ?_ ?_
    · simp [hk, h2]
    · simp only [hk, h2]
      rw [max_eq_right (by linarith [hg0 x]), min_eq_right (by linarith)]
      ring
  have hcases : ∀ z : ℂ, 0 ≤ z.im ∨ (∃ x t, 0 < t ∧ t ≤ 1 ∧ z = ⟨x, t * g x⟩) ∨
      ∃ x y, y < 0 ∧ z = ⟨x, g x + y⟩ := by
    intro z
    rcases le_or_gt 0 z.im with h | h
    · exact Or.inl h
    rcases le_or_gt (g z.re) z.im with h' | h'
    · refine Or.inr (Or.inl ⟨z.re, z.im / g z.re, div_pos_of_neg_of_neg h (hg0 _), ?_, ?_⟩)
      · rwa [div_le_one_of_neg (hg0 _)]
      · rw [div_mul_cancel₀ _ (hg0 _).ne]
    · exact Or.inr (Or.inr ⟨z.re, z.im - g z.re, by linarith, Complex.ext rfl (by simp)⟩)
  have hb : Function.Bijective k := by
    constructor
    · intro z w h
      have him := congrArg Complex.im h
      have hre := congrArg Complex.re h
      rcases hcases z with hz | ⟨x, t, h0, h1, rfl⟩ | ⟨x, y, hy, rfl⟩ <;>
        rcases hcases w with hw | ⟨x', t', h0', h1', rfl⟩ | ⟨x', y', hy', rfl⟩
      · rwa [hup z hz, hup w hw] at h
      · rw [hup z hz, hmid _ _ h0'.le h1'] at him
        simp only at him
        linarith
      · rw [hup z hz, hlow _ _ hy'.le] at him
        simp only at him
        linarith
      · rw [hup w hw, hmid _ _ h0.le h1] at him
        simp only at him
        linarith
      · rw [hmid _ _ h0.le h1, hmid _ _ h0'.le h1'] at him hre
        simp only at him hre
        obtain rfl : t = t' := by linarith
        have hm' : StrictMono fun x => (1 - t) * x + t * f x := fun u v huv => by
          have := hm huv
          simp only
          nlinarith
        rw [hm'.injective hre]
      · rw [hmid _ _ h0.le h1, hlow _ _ hy'.le] at him
        simp only at him
        linarith
      · rw [hup w hw, hlow _ _ hy.le] at him
        simp only at him
        linarith
      · rw [hmid _ _ h0'.le h1', hlow _ _ hy.le] at him
        simp only at him
        linarith
      · rw [hlow _ _ hy.le, hlow _ _ hy'.le] at him hre
        simp only at him hre
        obtain rfl : y = y' := by linarith
        rw [hm.injective hre]
    · intro w
      rcases le_total 0 w.im with h | h
      · exact ⟨w, hup w h⟩
      rcases le_total (-2) w.im with h' | h'
      · obtain ⟨x, hx⟩ := exists_mean_eq hf hs hm (t := -w.im / 2) (by linarith) (by linarith) w.re
        refine ⟨⟨x, -w.im / 2 * g x⟩, ?_⟩
        rw [hmid _ _ (by linarith) (by linarith)]
        exact Complex.ext hx (by simp; ring)
      · obtain ⟨x, hx⟩ := hs w.re
        refine ⟨⟨x, g x + (w.im + 2)⟩, ?_⟩
        rw [hlow _ _ (by linarith)]
        exact Complex.ext hx (by simp)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_bijective hkc hb
  exact ⟨Φ, fun z hz => (hΦ z).trans (hup z hz), fun x t h0 h1 => (hΦ _).trans (hmid x t h0 h1),
    fun x y hy => (hΦ _).trans (hlow x y hy)⟩

end Jordan

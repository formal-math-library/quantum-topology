/-
The parity of the number of simple zeros of a continuous function on an interval.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The parity of the number of simple zeros

A continuous real function on an interval which is not zero at the ends has an even number of
simple zeros if its values at the two ends have the same sign, and an odd number otherwise, when
all its zeros are simple.

## Main results

* `Published2.SimpleZeros.eventually_mul_neg`: a function changes its sign at a simple zero.
* `Published2.SimpleZeros.even_card_iff`: the parity of the number of zeros.
-/

open Set Filter Topology

namespace Published2.SimpleZeros

variable {g : ℝ → ℝ} {a b t : ℝ}

/-- A real function changes its sign at a zero where its derivative is not zero. -/
theorem eventually_mul_neg {g' : ℝ} (h : HasDerivAt g g' t) (h' : g' ≠ 0) (h₀ : g t = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (t - ε) * g (t + ε) < 0 := by
  have key := hasDerivAt_iff_tendsto_slope_zero.1 h
  have h₁ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < g' * (ε⁻¹ * g (t + ε)) := by
    have : Tendsto (fun ε => g' * (ε⁻¹ * g (t + ε))) (𝓝[≠] (0 : ℝ)) (𝓝 (g' * g')) := by
      refine (key.const_mul g').congr fun ε => ?_
      rw [h₀, sub_zero, smul_eq_mul]
    exact this.eventually (lt_mem_nhds (mul_self_pos.2 h'))
  have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g' * (ε⁻¹ * g (t + ε)) :=
    h₁.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h)
  have h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g' * ((-ε)⁻¹ * g (t + -ε)) := by
    have : Tendsto (fun ε : ℝ => -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_neg (G := ℝ)).tendsto 0
        rw [neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa using (ne_of_gt hε : ε ≠ 0)
    exact this.eventually h₁
  filter_upwards [h₂, h₃, self_mem_nhdsWithin] with ε h₂ h₃ (hε : 0 < ε)
  have h₄ := mul_pos h₂ h₃
  rw [← sub_eq_add_neg] at h₄
  have h₅ : g' * (ε⁻¹ * g (t + ε)) * (g' * ((-ε)⁻¹ * g (t - ε))) =
      -((g' * ε⁻¹) ^ 2 * (g (t - ε) * g (t + ε))) := by
    rw [inv_neg]
    ring
  rw [h₅] at h₄
  have : 0 < (g' * ε⁻¹) ^ 2 := by positivity
  nlinarith

/-- A continuous function without zeros on an interval has values of one sign at the two ends. -/
theorem mul_pos_of_forall_ne (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, g t ≠ 0) : 0 < g a * g b := by
  by_contra! hn
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc a b, g t = 0 := by
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · exact intermediate_value_Icc hab hg ⟨ha'.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab hg ⟨by nlinarith, ha'.le⟩
  exact h t ht ht'

/-- **The parity of the number of simple zeros.**  Let `g` be continuous on `[a, b]`, not zero at
the ends, with the finite set `s` of zeros, all of them simple.  The number of zeros is even exactly
when `g a` and `g b` have the same sign. -/
theorem even_card_iff (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (ha : g a ≠ 0) (hb : g b ≠ 0)
    (s : Finset ℝ) (hs : ∀ t, t ∈ s ↔ t ∈ Icc a b ∧ g t = 0)
    (hd : ∀ t ∈ s, ∃ g', HasDerivAt g g' t ∧ g' ≠ 0) : Even s.card ↔ 0 < g a * g b := by
  induction hn : s.card generalizing a s with
  | zero =>
    have : 0 < g a * g b := mul_pos_of_forall_ne hab hg fun t ht h => by
      have := (hs t).2 ⟨ht, h⟩
      rw [Finset.card_eq_zero.1 hn] at this
      exact Finset.notMem_empty _ this
    simp [this]
  | succ n ih =>
    -- the first zero `t`, and a point `t + ε` behind it before the next one
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t, ht, htmin⟩ : ∃ t ∈ s, ∀ u ∈ s, t ≤ u := ⟨s.min' hne, s.min'_mem hne, s.min'_le⟩
    obtain ⟨⟨hat, htb⟩, ht₀⟩ := (hs t).1 ht
    have hat' : a < t := lt_of_le_of_ne hat fun h => ha (h ▸ ht₀)
    have htb' : t < b := lt_of_le_of_ne htb fun h => hb (h ▸ ht₀)
    obtain ⟨g', hg', hg'₀⟩ := hd t ht
    have h₁ := eventually_mul_neg hg' hg'₀ ht₀
    have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < t - a ∧ ε < b - t :=
      ((gt_mem_nhds (sub_pos.2 hat')).and (gt_mem_nhds (sub_pos.2 htb'))).filter_mono
        nhdsWithin_le_nhds
    have h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ s.erase t, t + ε < u := by
      refine (Finset.eventually_all _).2 fun u hu => ?_
      have hu' : t < u := lt_of_le_of_ne (htmin u (Finset.mem_of_mem_erase hu))
        (Finset.ne_of_mem_erase hu).symm
      exact ((gt_mem_nhds (sub_pos.2 hu')).filter_mono nhdsWithin_le_nhds).mono fun ε h => by
        linarith
    obtain ⟨ε, ⟨⟨h₁, h₂, h₂'⟩, h₃⟩, hε : 0 < ε⟩ :=
      (((h₁.and h₂).and h₃).and self_mem_nhdsWithin).exists
    have hac : a ≤ t + ε := by linarith
    have hcb : t + ε ≤ b := by linarith
    have hc : g (t + ε) ≠ 0 := fun h => by simp [h] at h₁
    have hpos : 0 < g a * g (t - ε) := by
      refine mul_pos_of_forall_ne (by linarith)
        (hg.mono (Icc_subset_Icc_right (by linarith))) fun u hu h => ?_
      have := htmin u ((hs u).2 ⟨⟨hu.1, by linarith [hu.2]⟩, h⟩)
      linarith [hu.2]
    have key := ih hcb (hg.mono (Icc_subset_Icc_left hac)) hc (s.erase t) (fun u => ?_)
      (fun u hu => hd u (Finset.mem_of_mem_erase hu)) (by rw [Finset.card_erase_of_mem ht]; omega)
    · rw [Nat.even_add_one, key, not_lt]
      have hcb' : g (t + ε) * g b ≠ 0 := mul_ne_zero hc hb
      have hneg : g a * g (t + ε) < 0 := by
        have := mul_neg_of_pos_of_neg hpos h₁
        have h₄ : g a * g (t - ε) * (g (t - ε) * g (t + ε)) =
            g (t - ε) ^ 2 * (g a * g (t + ε)) := by ring
        rw [h₄] at this
        by_contra! h
        exact absurd this (not_lt.2 (mul_nonneg (sq_nonneg _) h))
      have h₅ : g a * g (t + ε) * (g (t + ε) * g b) = g (t + ε) ^ 2 * (g a * g b) := by ring
      have h₆ : 0 < g (t + ε) ^ 2 := by positivity
      constructor
      · intro h
        have h' := mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne h hcb')
        rw [h₅] at h'
        exact (pos_iff_pos_of_mul_pos h').1 h₆
      · intro h
        by_contra! h'
        have h'' := mul_neg_of_neg_of_pos hneg h'
        rw [h₅] at h''
        exact absurd h'' (not_lt.2 (mul_pos h₆ h).le)
    · rw [Finset.mem_erase, hs u]
      constructor
      · rintro ⟨hu, h, h₀⟩
        exact ⟨⟨(h₃ u (Finset.mem_erase.2 ⟨hu, (hs u).2 ⟨h, h₀⟩⟩)).le, h.2⟩, h₀⟩
      · rintro ⟨h, h₀⟩
        exact ⟨by rintro rfl; linarith [h.1], ⟨by linarith [h.1], h.2⟩, h₀⟩

end Published2.SimpleZeros

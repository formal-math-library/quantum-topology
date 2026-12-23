/-
The pushed lower arcs to the levels of a flat graph in the climbing half of the annulus.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.MeridianArc
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Crossing

/-!
# Pushed lower arcs and the levels of a flat graph

The arc of a lower circle from the meridian to the middle of the annulus stays between two
translates of the longitude, so once pushed it has risen by the number of turns there and has met
every translate of a flat graph by a whole number up to that.

## Main result

* `FloerTheory.NegativeDefinite.exists_annulus_arcs`: the arcs.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Winding
open scoped Manifold ContDiff Real

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- **The arcs to the levels.**  From a crossing of a pushed lower circle with the meridian at a
height in `[0, 1)` arcs of it shorter than a turn lead, in the direction of growing first
coordinate, to the translates by `1, …, a` of a flat graph that is positive at the meridian. -/
theorem exists_annulus_arcs (h : IsPush F a w) {g : ℝ → ℝ} (hg : IsFlatGraph F w g) (hg0 : 0 < g 0)
    (k : Fin (t + 1)) {α v₀ : ℝ} (hv₀ : v₀ ∈ Ico (0 : ℝ) 1)
    (e₀ : h.map (F.lower k (Circle.exp α)) = F.torus (0, v₀)) :
    ∃ (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), Q α = (0, v₀) ∧ HasDerivAt Q v α ∧
      (fun θ => h.map (F.lower k (Circle.exp θ))) =ᶠ[𝓝 α] F.torus ∘ Q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ a → ∃ (β : ℝ) (q : ℝ → ℝ × ℝ), |β - α| < 2 * π ∧
        ContinuousOn q (uIcc α β) ∧
        q α = (0, v₀) ∧
        (∀ θ ∈ uIcc α β, (q θ).1 ∈ Icc (0 : ℝ) (2 * w) ∧
          h.map (F.lower k (Circle.exp θ)) = F.torus (q θ) ∧ (θ ≠ α → 0 < (q θ).1)) ∧
        (q β).2 = g (q β).1 + n ∧ 0 < (q β).1 ∧ 0 < v.1 * (β - α) := by
  have hw := h.pos
  have hle := h.le_radius
  have hR := F.radius_pos
  obtain ⟨e₁, hev⟩ := h.eventually_lower_eq
    (fun p hp => h.torus_ne_pushBand (x := (0, v₀)) (by simp [hw.le]) hp) e₀
  obtain ⟨θ₂, q, hθ₂, hqc, hq0, hqe, hq, Q, v, hQ, hv, hcQ, hsgn⟩ := exists_meridian_arc h k e₁
  refine ⟨Q, v, hQ, hv, hev.trans hcQ, fun n hn1 hna => ?_⟩
  -- the height stays between two translates of the longitude
  have hlev : ∀ θ ∈ uIcc α θ₂, ∀ m : ℤ, F.radius / 4 ≤ |(q θ).2 - m| := fun θ hθ m =>
    le_abs_of_lower (by
      obtain ⟨h0, h1⟩ := (hq θ hθ).1
      rw [abs_of_nonneg h0]
      linarith) (hq θ hθ).2.1 m
  have hstrip : ∀ θ ∈ uIcc α θ₂, (q θ).2 ∈ Ioo 0 1 := fun θ hθ => by
    have hc : ContinuousOn (fun θ => (q θ).2) (uIcc α θ) :=
      continuous_snd.comp_continuousOn (hqc.mono (uIcc_subset_uIcc left_mem_uIcc hθ))
    have key : ∀ m : ℤ, (m : ℝ) ∉ uIcc (q α).2 (q θ).2 := fun m hm => by
      obtain ⟨θ', hθ', e⟩ := intermediate_value_uIcc hc hm
      have := hlev θ' (uIcc_subset_uIcc left_mem_uIcc hθ hθ') m
      rw [show (q θ').2 = m from e, sub_self, abs_zero] at this
      linarith
    have k0 := key 0
    have k1 := key 1
    rw [hq0, mem_uIcc, not_or, not_and, not_and] at k0 k1
    push_cast at k0 k1
    exact ⟨not_le.1 fun hle' => k0.2 hle' hv₀.1, not_le.1 fun hle' => k1.1 hv₀.2.le hle'⟩
  set q' : ℝ → ℝ × ℝ := fun θ => ((q θ).1, (q θ).2 + pushTurns a ((q θ).1 / w - 2)) with hq'
  have hq'c : ContinuousOn q' (uIcc α θ₂) :=
    (continuous_fst.comp_continuousOn hqc).prodMk ((continuous_snd.comp_continuousOn hqc).add
      ((contDiff_pushTurns a).continuous.comp_continuousOn
        (((continuous_fst.comp_continuousOn hqc).div_const w).sub continuousOn_const)))
  have hT0 : pushTurns a (-2) = 0 := pushTurns_of_le a (by norm_num)
  set H : ℝ → ℝ := fun θ => (q' θ).2 - g (q' θ).1 with hH
  have hHc : ContinuousOn H (uIcc α θ₂) := (continuous_snd.comp_continuousOn hq'c).sub
    (hg.contDiff.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hq'c))
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hHα : H α < n := by
    simp only [hH, hq', hq0, zero_div, zero_sub, hT0]
    linarith [hv₀.2]
  have hH₂ : (n : ℝ) ≤ H θ₂ := by
    have hTa : pushTurns a ((2 * w) / w - 2) = a := by
      rw [mul_div_assoc, div_self hw.ne', mul_one, sub_self, pushTurns_of_nonpos a le_rfl,
        Real.smoothStep_of_ge (by norm_num) le_rfl, mul_one]
    have hgs := (abs_le.1 (hg.small (2 * w) ⟨by linarith, le_rfl⟩).1).2
    have hl := hlev θ₂ right_mem_uIcc 0
    have hpos := (hstrip θ₂ right_mem_uIcc).1
    rw [Int.cast_zero, sub_zero, abs_of_pos hpos] at hl
    have : (n : ℝ) ≤ a := by exact_mod_cast hna
    simp only [hH, hq', hqe, hTa]
    linarith
  obtain ⟨β, hβ, hHβ⟩ := intermediate_value_uIcc hHc (mem_uIcc.2 (Or.inl ⟨hHα.le, hH₂⟩))
  have hsub : uIcc α β ⊆ uIcc α θ₂ := uIcc_subset_uIcc left_mem_uIcc hβ
  refine ⟨β, q', (abs_sub_left_of_mem_uIcc hβ).trans_lt hθ₂, hq'c.mono hsub,
    by simp [hq', hq0, hT0], fun θ hθ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hI, e, hne⟩ := hq θ (hsub hθ)
    refine ⟨hI, ?_, hne⟩
    rw [e]
    exact h.map_torus (by rw [abs_of_nonneg hI.1]; linarith [hI.2])
  · simp only [hH] at hHβ
    linarith
  · refine lt_of_le_of_ne (hq β hβ).1.1 fun e => ?_
    have e' : (q β).1 = 0 := e.symm
    simp only [hH, hq', e', zero_div, zero_sub, hT0] at hHβ
    linarith [(hstrip β hβ).2]
  · rcases mem_uIcc.1 hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mul_pos ?_ (sub_pos.2 (lt_of_le_of_ne h1 fun e => hHα.ne (e ▸ hHβ)))
      exact pos_of_mul_pos_left hsgn (by linarith)
    · refine mul_pos_of_neg_of_neg ?_ (sub_neg.2 (lt_of_le_of_ne h2 fun e => hHα.ne (e ▸ hHβ)))
      exact neg_of_mul_pos_left hsgn (by linarith)

end FloerTheory.NegativeDefinite

end

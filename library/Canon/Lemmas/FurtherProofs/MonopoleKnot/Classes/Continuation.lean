/-
Continuation of functions along the lines of a product.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuation along lines

Let some functions on open sets of a product of an interval with a space `N` be distinguished, near
each point, such that two of them have a ratio which does not depend on the time.  If a function on
a slice differs from them by distinguished functions on `N`, then it determines one which is
distinguished near every point.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_of_line`: the continuation.
-/

open Set Filter
open scoped Topology

namespace FurtherProofs.MonopoleKnot

variable {N : Type*} [TopologicalSpace N] {P : (ℝ × N → ℂ) → ℝ × N → Prop}
  {Q : (N → ℂ) → N → Prop} {O : Set ℝ} {f f' : ℝ × N → ℂ}

omit [TopologicalSpace N] in
/-- The ratio of two distinguished functions along an interval is constant. -/
private theorem ratio_eq (h4 : ∀ f f' p, P f p → P f' p →
      ∀ᶠ t in 𝓝 p.1, f (t, p.2) / f' (t, p.2) = f p / f' p) {J : Set ℝ} (hJ : J.OrdConnected)
    {y : N} (hf : ∀ r ∈ J, P f (r, y)) (hf' : ∀ r ∈ J, P f' (r, y)) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) : f (s, y) / f' (s, y) = f (t, y) / f' (t, y) :=
  hJ.isPreconnected.induction₂ (fun s t => f (s, y) / f' (s, y) = f (t, y) / f' (t, y))
    (fun s hs => ((h4 f f' _ (hf s hs) (hf' s hs)).filter_mono nhdsWithin_le_nhds).mono
      fun _ => Eq.symm) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hs ht

/-- **Continuation along lines.** -/
theorem exists_forall_of_line (hO : IsOpen O) (hO' : O.OrdConnected)
    (h0 : ∀ f p, P f p → f p ≠ 0) (h1 : ∀ f p, P f p → ∀ᶠ q in 𝓝 p, P f q)
    (h2 : ∀ f f' p, P f p → f' =ᶠ[𝓝 p] f → P f' p) (h3 : ∀ t ∈ O, ∀ y, ∃ f, P f (t, y))
    (h4 : ∀ f f' p, P f p → P f' p → ∀ᶠ t in 𝓝 p.1, f (t, p.2) / f' (t, p.2) = f p / f' p)
    (h5 : ∀ a f p, Q a p.2 → P f p → P (fun q => a q.2 * f q) p)
    (h6 : ∀ f f' t y, P f (t, y) → P f' (t, y) → Q (fun z => f (t, z) / f' (t, z)) y)
    {c : ℝ} (hc : c ∈ O) {g : N → ℂ} (hg : ∀ f y, P f (c, y) → Q (fun z => g z / f (c, z)) y) :
    ∃ f, ∀ t ∈ O, ∀ y, P f (t, y) := by
  classical
  -- near a point
  have hn {f : ℝ × N → ℂ} {t : ℝ} {y : N} (h : P f (t, y)) :
      ∃ ε > 0, ∀ᶠ z in 𝓝 y, ∀ r ∈ Metric.ball t ε, P f (r, z) := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h1 _ _ h)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ε, hε, mem_of_superset hV fun z hz r hr => hUV ⟨hεU hr, hz⟩⟩
  have hb (t ε : ℝ) : (Metric.ball t ε).OrdConnected := by
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo
  -- existence along an interval
  have hE (y : N) {s t : ℝ} (hs : s ∈ O) (ht : t ∈ O) : ∃ f, ∀ r ∈ uIcc s t, P f (r, y) := by
    refine hO'.isPreconnected.induction₂ (fun s t => ∃ f, ∀ r ∈ uIcc s t, P f (r, y))
      (fun s hs => ?_) (fun s t u _ _ _ => ?_) (fun s t _ _ h => uIcc_comm s t ▸ h) hs ht
    · obtain ⟨f, hf⟩ := h3 s hs y
      obtain ⟨ε, hε, h⟩ := hn hf
      exact Eventually.filter_mono nhdsWithin_le_nhds (mem_of_superset (Metric.ball_mem_nhds s hε)
        fun t ht => ⟨f, fun r hr => h.self_of_nhds r
          ((hb s ε).uIcc_subset (Metric.mem_ball_self hε) ht hr)⟩)
    · -- two intervals with a common end
      have key : ∀ s u, s ≤ t → t ≤ u → (∃ f, ∀ r ∈ uIcc s t, P f (r, y)) →
          (∃ f, ∀ r ∈ uIcc t u, P f (r, y)) → ∃ f, ∀ r ∈ uIcc s u, P f (r, y) := by
        rintro s u hst htu ⟨f, hf⟩ ⟨f', hf'⟩
        rw [uIcc_of_le hst] at hf
        rw [uIcc_of_le htu] at hf'
        have hft := hf t ⟨hst, le_rfl⟩
        have hft' := hf' t ⟨le_rfl, htu⟩
        refine ⟨fun q => if q.1 ≤ t then f q else f (t, q.2) / f' (t, q.2) * f' q, fun r hr => ?_⟩
        rw [uIcc_of_le (hst.trans htu)] at hr
        rcases lt_trichotomy r t with h | rfl | h
        · exact h2 _ _ _ (hf r ⟨hr.1, h.le⟩) (mem_of_superset
            ((isOpen_Iio.preimage continuous_fst).mem_nhds h) fun q hq => if_pos (le_of_lt hq))
        · refine h2 _ _ _ hft ?_
          obtain ⟨ε, hε, h⟩ := hn hft
          obtain ⟨ε', hε', h'⟩ := hn hft'
          filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds r (lt_min hε hε')) (h.and h')]
            with q hq
          split_ifs
          · rfl
          · rw [ratio_eq h4 (hb r (min ε ε')) (f := f) (f' := f')
              (fun s hs => hq.2.1 s (Metric.ball_subset_ball (min_le_left _ _) hs))
              (fun s hs => hq.2.2 s (Metric.ball_subset_ball (min_le_right _ _) hs))
              (Metric.mem_ball_self (lt_min hε hε')) hq.1, div_mul_cancel₀]
            exact h0 _ _ (hq.2.2 _ (Metric.ball_subset_ball (min_le_right _ _) hq.1))
        · exact h2 _ _ _ (h5 _ _ _ (h6 f f' t y hft hft') (hf' r ⟨h.le, hr.2⟩)) (mem_of_superset
            ((isOpen_Ioi.preimage continuous_fst).mem_nhds h) fun q hq => if_neg (not_le.2 hq))
      intro hst htu
      have hsub (h : u ∈ uIcc s t ∨ s ∈ uIcc t u) : ∃ f, ∀ r ∈ uIcc s u, P f (r, y) := by
        rcases h with h | h
        · exact hst.imp fun f hf r hr => hf r (uIcc_subset_uIcc_left h hr)
        · exact htu.imp fun f hf r hr => hf r (uIcc_subset_uIcc_right h hr)
      rcases le_total s t with h | h <;> rcases le_total t u with h' | h'
      · exact key s u h h' hst htu
      · exact hsub ((le_total s u).imp (mem_uIcc_of_le · h') (mem_uIcc_of_ge · h))
      · exact hsub ((le_total u s).imp (mem_uIcc_of_ge h') (mem_uIcc_of_le h))
      · rw [uIcc_comm s t] at hst
        rw [uIcc_comm t u] at htu
        exact uIcc_comm u s ▸ key u s h' h htu hst
  choose! F hF using fun (t : ℝ) (ht : t ∈ O) (y : N) => hE y hc ht
  refine ⟨fun q => g q.2 / F q.1 q.2 (c, q.2) * F q.1 q.2 q, fun t ht y => ?_⟩
  have ht' := hF t ht y
  refine h2 _ _ _ (h5 _ _ _ (hg _ y (ht' c left_mem_uIcc)) (ht' t right_mem_uIcc)) ?_
  obtain ⟨ε, hε, h⟩ := hn (ht' t right_mem_uIcc)
  have h7 : ∀ᶠ z in 𝓝 y, ∀ r ∈ uIcc c t, P (F t y) (r, z) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun r hr =>
      (continuous_swap.tendsto (y, r)).eventually (h1 _ _ (ht' r hr))
  filter_upwards [prod_mem_nhds (inter_mem (Metric.ball_mem_nhds t hε) (hO.mem_nhds ht))
    (h.and h7)] with q hq
  have h8 : ∀ r ∈ uIcc c q.1, P (F t y) (r, q.2) := fun r hr =>
    (uIcc_subset_uIcc_union_uIcc (b := t) hr).elim (hq.2.2 r) fun hr => hq.2.1 r
      ((hb t ε).uIcc_subset (Metric.mem_ball_self hε) hq.1.1 hr)
  have h9 := hF q.1 hq.1.2 q.2
  have h10 := ratio_eq h4 ordConnected_uIcc h9 h8 left_mem_uIcc right_mem_uIcc
  have h11 := h0 _ _ (h9 c left_mem_uIcc)
  have h12 := h0 _ _ (h8 c left_mem_uIcc)
  have h13 := h0 _ _ (h8 q.1 right_mem_uIcc)
  rw [div_eq_div_iff h12 h13] at h10
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff h11 h12, mul_assoc, mul_assoc]
  congr 1
  linear_combination -h10

end FurtherProofs.MonopoleKnot

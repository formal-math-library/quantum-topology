/-
Pushing the complement of the interior of a compact set off the set along a transverse flow.
-/
import Canon.Lemmas.FurtherProofs.Exterior.TransverseCollar

/-!
# Pushing off a compact set along the flow

When a flow crosses the frontier of a compact set outwards, moving each point outside the
interior along its orbit, by a time that decreases to zero across a collar, moves the frontier off
the set at every positive stage and keeps the points outside outside.

## Main results

* `HQFTExterior.exists_pushOff`: the times.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace HQFTExterior

/-- Times for pushing the complement of the interior off the set, zero outside the band of a
collar. -/
theorem exists_pushOff {M : Type*} [TopologicalSpace M] [T2Space M] {θ : ℝ → M → M}
    (hθ : Continuous fun p : ℝ × M => θ p.1 p.2) (h0 : ∀ x, θ 0 x = x)
    (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x)) {A B : Set M} (hA : IsCompact A) {ε : ℝ}
    (hε : 0 < ε) (hB : IsOpen B) {τ : M → ℝ} (hτc : ContinuousOn τ B)
    (hτ : ∀ q ∈ B, τ q ∈ Ioo (-ε) ε ∧ θ (-τ q) q ∈ frontier A)
    (hθτ : ∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) ε, θ t p ∈ B ∧ τ (θ t p) = t)
    (hneg : ∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) 0, θ t p ∈ interior A)
    (hpos : ∀ p ∈ frontier A, ∀ t ∈ Ioo 0 ε, θ t p ∉ A) :
    ∃ φ : M → ℝ, ContinuousOn φ (interior A)ᶜ ∧ (∀ q, q ∉ B → φ q = 0) ∧
      ∀ q ∉ interior A, ∀ t ∈ Icc (0 : ℝ) 1, θ (t * φ q) q ∉ interior A ∧
        (0 < t ∨ q ∉ A → θ (t * φ q) q ∉ A) := by
  classical
  have hfwd : ∀ t x, θ t (θ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, h0]
  have hFc : IsCompact (frontier A) :=
    hA.of_isClosed_subset isClosed_frontier hA.isClosed.frontier_subset
  set C := (fun a : ℝ × M => θ a.1 a.2) '' (Icc 0 (ε / 2) ×ˢ frontier A)
  have hC : IsClosed C := ((isCompact_Icc.prod hFc).image hθ).isClosed
  have hnonneg : ∀ q ∈ B, q ∉ interior A → 0 ≤ τ q := fun q hq hqA => not_lt.1 fun h => hqA <| by
    have := hneg _ (hτ q hq).2 _ ⟨(hτ q hq).1.1, h⟩
    rwa [hfwd] at this
  let φ : M → ℝ := fun q => if q ∈ B then max 0 (ε / 2 - τ q) else 0
  have hzero : ∀ q ∉ interior A, q ∉ C → φ q = 0 := fun q hqA hqC => by
    by_cases hq : q ∈ B
    · simp only [φ, if_pos hq]
      refine max_eq_left (not_lt.1 fun h => hqC ⟨(τ q, θ (-τ q) q),
        ⟨⟨hnonneg q hq hqA, by linarith⟩, (hτ q hq).2⟩, hfwd _ _⟩)
    · simp only [φ, if_neg hq]
  refine ⟨φ, fun q hqA => ?_, fun q hq => if_neg hq, fun q hqA t ht => ?_⟩
  · by_cases hq : q ∈ B
    · refine (ContinuousAt.congr ?_ (eventually_of_mem (hB.mem_nhds hq)
        fun x hx => (if_pos hx).symm)).continuousWithinAt
      exact (continuous_max.comp_continuousOn (continuousOn_const.prodMk
        (continuousOn_const.sub hτc))).continuousAt (hB.mem_nhds hq)
    · have hqC : q ∉ C := by
        rintro ⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩
        exact hq (hθτ p hp s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (if_neg hq)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hqC)] with x hxA hxC
      exact hzero x hxA hxC
  · by_cases hz : t * φ q = 0
    · rw [hz, h0]
      refine ⟨hqA, fun h hmem => ?_⟩
      obtain ht0 | hφ := mul_eq_zero.1 hz
      · exact h.elim (fun h => h.ne' ht0) (fun h => h hmem)
      · have hp : q ∈ frontier A := ⟨subset_closure hmem, hqA⟩
        obtain ⟨hqB, e⟩ := hθτ q hp 0 ⟨neg_neg_of_pos hε, hε⟩
        rw [h0] at hqB e
        have h2 : ε / 2 - τ q ≤ φ q := by simp only [φ, if_pos hqB, le_max_right]
        linarith
    · obtain ⟨ht0, hφ⟩ := mul_ne_zero_iff.1 hz
      have hq : q ∈ B := by_contra fun hq => hφ (if_neg hq)
      have h1 := hnonneg q hq hqA
      have h2 : φ q = ε / 2 - τ q := by
        simp only [φ, if_pos hq] at hφ ⊢
        exact max_eq_right (le_of_not_ge fun h => hφ (max_eq_left h))
      have h3 : 0 < φ q := lt_of_le_of_ne
        (by simp only [φ, if_pos hq]; exact le_max_left _ _) (Ne.symm hφ)
      have hpush : θ (t * φ q) q ∉ A := by
        have e := hpos _ (hτ q hq).2 (t * φ q + τ q)
          ⟨by linarith [mul_pos (ht.1.lt_of_ne' ht0) h3],
            by linarith [mul_le_of_le_one_left h3.le ht.2]⟩
        rwa [hadd, hfwd] at e
      exact ⟨fun h => hpush (interior_subset h), fun _ => hpush⟩

end HQFTExterior

end

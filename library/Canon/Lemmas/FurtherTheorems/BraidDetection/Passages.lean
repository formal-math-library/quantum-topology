/-
The whole part of a continuous function counts its signed passages of whole numbers.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Signed passages of whole numbers

A continuous function on an interval that passes finitely many times through whole numbers, each
time upwards or downwards, changes its whole part by the number of the passages upwards less that
of the passages downwards.

## Main results

* `FurtherTheorems.BraidDetection.sum_passages`: the count.
-/

open Filter Set
open scoped Topology

namespace FurtherTheorems.BraidDetection

/-- A continuous function without whole values keeps its whole part. -/
theorem floor_eq_of_forall_ne {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hθ : ContinuousOn θ (Icc a b))
    (h : ∀ t ∈ Icc a b, ∀ j : ℤ, θ t ≠ j) : ⌊θ b⌋ = ⌊θ a⌋ := by
  rcases lt_trichotomy ⌊θ b⌋ ⌊θ a⌋ with hlt | heq | hlt
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hab hθ
      ⟨(Int.floor_lt.1 hlt).le, Int.floor_le (θ a)⟩
    exact absurd he (h t ht _)
  · exact heq
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hθ
      ⟨(Int.floor_lt.1 hlt).le, Int.floor_le (θ b)⟩
    exact absurd he (h t ht _)

/-- **The signed passages of whole numbers add up to the change of the whole part.**  The finite
set `S` holds the times in `[a, b]` at which `θ` takes a whole number as value, none of them an end
of the interval, and at each of them `θ` passes upwards or downwards as `up` tells. -/
theorem sum_passages {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hθ : ContinuousOn θ (Icc a b))
    (S : Finset ℝ) (up : ℝ → Bool) (hin : ∀ t ∈ S, t ∈ Ioo a b ∧ ∃ j : ℤ, θ t = j)
    (hS : ∀ t ∈ Icc a b, (∃ j : ℤ, θ t = j) → t ∈ S)
    (hup : ∀ t ∈ S, ∀ᶠ u in 𝓝 t, (u < t → if up t = true then θ u < θ t else θ t < θ u) ∧
      (t < u → if up t = true then θ t < θ u else θ u < θ t)) :
    ∑ t ∈ S, (if up t = true then (1 : ℤ) else -1) = ⌊θ b⌋ - ⌊θ a⌋ := by
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    rw [floor_eq_of_forall_ne hab hθ fun t ht j hj => absurd (hS t ht ⟨j, hj⟩) (by simp),
      sub_self, Finset.sum_empty]
  | insert m s hs ih =>
    obtain ⟨⟨ham, hmb⟩, j, hj⟩ := hin m (Finset.mem_insert_self m s)
    have hcm : ContinuousAt θ m := hθ.continuousAt (Icc_mem_nhds ham hmb)
    have hnear : ∀ᶠ u in 𝓝 m, θ u ∈ Ioo ((j : ℝ) - 1) (j + 1) :=
      hcm.eventually (Ioo_mem_nhds (by rw [hj]; linarith) (by rw [hj]; linarith))
    have hev := hnear.and (hup m (Finset.mem_insert_self m s))
    -- a time just before the last passage and one just after it
    obtain ⟨c, ⟨⟨hc, hc', -⟩, hac, hsc⟩, hcm'⟩ : ∃ c, ((θ c ∈ Ioo ((j : ℝ) - 1) (j + 1) ∧
        (c < m → if up m = true then θ c < θ m else θ m < θ c) ∧
          (m < c → if up m = true then θ m < θ c else θ c < θ m)) ∧
        a < c ∧ ∀ t ∈ s, t < c) ∧ c < m :=
      (((hev.filter_mono nhdsWithin_le_nhds).and
        (((eventually_gt_nhds ham).and ((s.eventually_all).2 fun t ht =>
          eventually_gt_nhds (hs t ht))).filter_mono nhdsWithin_le_nhds)).and
            (self_mem_nhdsWithin (s := Iio m))).exists
    obtain ⟨d, ⟨⟨hd, -, hd'⟩, hdb⟩, hmd⟩ : ∃ d, ((θ d ∈ Ioo ((j : ℝ) - 1) (j + 1) ∧
        (d < m → if up m = true then θ d < θ m else θ m < θ d) ∧
          (m < d → if up m = true then θ m < θ d else θ d < θ m)) ∧ d < b) ∧ m < d :=
      (((hev.filter_mono nhdsWithin_le_nhds).and
        ((eventually_lt_nhds hmb).filter_mono nhdsWithin_le_nhds)).and
            (self_mem_nhdsWithin (s := Ioi m))).exists
    have hms : m ∉ s := fun h => lt_irrefl m (hs m h)
    have hIH := ih hac.le (hθ.mono (Icc_subset_Icc_right (hcm'.trans hmb).le))
      (fun t ht => ⟨⟨(hin t (Finset.mem_insert_of_mem ht)).1.1, hsc t ht⟩,
        (hin t (Finset.mem_insert_of_mem ht)).2⟩)
      (fun t ht hjt => (Finset.mem_insert.1 (hS t ⟨ht.1, ht.2.trans (hcm'.trans hmb).le⟩
        hjt)).resolve_left fun h => by linarith [ht.2])
      fun t ht => hup t (Finset.mem_insert_of_mem ht)
    have hdb' : ⌊θ b⌋ = ⌊θ d⌋ := floor_eq_of_forall_ne hdb.le
      (hθ.mono (Icc_subset_Icc_left (ham.trans hmd).le)) fun t ht i hi => by
        rcases Finset.mem_insert.1 (hS t ⟨(ham.trans hmd).le.trans ht.1, ht.2⟩ ⟨i, hi⟩) with h | h
        · linarith [ht.1]
        · linarith [ht.1, hs t h]
    have hfl : ∀ {x : ℝ}, x ∈ Ioo ((j : ℝ) - 1) (j + 1) → (x < j → ⌊x⌋ = j - 1) ∧
        (j < x → ⌊x⌋ = j) := fun hx =>
      ⟨fun h => Int.floor_eq_iff.2 ⟨by push_cast; exact hx.1.le, by push_cast; linarith⟩,
        fun h => Int.floor_eq_iff.2 ⟨h.le, hx.2⟩⟩
    rw [Finset.sum_insert hms, hIH, hdb']
    have hc1 := hc' hcm'
    have hd1 := hd' hmd
    rw [hj] at hc1 hd1
    cases hm : up m
    · simp only [hm, Bool.false_eq_true, if_false] at hc1 hd1 ⊢
      rw [(hfl hc).2 hc1, (hfl hd).1 hd1]
      ring
    · simp only [hm, if_true] at hc1 hd1 ⊢
      rw [(hfl hc).1 hc1, (hfl hd).2 hd1]
      ring

end FurtherTheorems.BraidDetection

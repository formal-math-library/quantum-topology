/-
The times of the composite of two cobordisms.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The times of a composite

The composite of two cobordisms with cylindrical ends contains the first one with its end, which
gets a finite length.

## Main definition

* `FurtherProofs.FoamMaps.IsEarlyTime`: the times of the first cobordism in the composite.  Those
  of the second one are the functions `r` for which `t ↦ 1 - r (1 - t)` has this property.

## Main results

* `FurtherProofs.FoamMaps.exists_isEarlyTime`: such functions exist.
* `FurtherProofs.FoamMaps.IsEarlyTime.range_eq`,
  `FurtherProofs.FoamMaps.IsEarlyTime.range_late`: their values.
-/

open scoped ContDiff
open Set RibbonGraphB

namespace FurtherProofs.FoamMaps

/-- The function `l` carries the times of a cobordism to those of a composite in which it is the
first part.  It takes half the time between `ε` and `1 - ε`, and the later end gets a finite
length. -/
structure IsEarlyTime (ε : ℝ) (l : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ l
  deriv_pos (t : ℝ) : 0 < deriv l t
  eq_self {t : ℝ} : t ≤ 0 → l t = t
  eq_half {t : ℝ} : t ∈ Icc ε (1 - ε) → l t = t / 2
  eq_end {t : ℝ} : 2 ≤ t → l t = 1 / 2 - ε / 4 * (t - 1)⁻¹

/-- Such functions exist. -/
theorem exists_isEarlyTime {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : ∃ l, IsEarlyTime ε l := by
  obtain ⟨k, hk, hk', hkl, hkr⟩ := exists_smooth_increasing_glue (f := fun t => 1 / 4 * Real.exp t)
    (g := fun t => t - 1) (a := 0) (b := 2) (contDiff_const.mul Real.contDiff_exp)
    (contDiff_id.sub contDiff_const)
    (fun t => by simp [Real.exp_pos]) (fun t => by simp) two_pos (by norm_num)
  have hk0 (t : ℝ) : 0 < k t := by
    rcases le_total t 0 with h | h
    · rw [hkl t h]
      positivity
    · refine lt_of_lt_of_le ?_ ((strictMono_of_deriv_pos hk').monotone h)
      rw [hkl 0 le_rfl]
      positivity
  obtain ⟨l, hl, hl', hll, hlr⟩ := exists_smooth_increasing_glue (f := id) (g := fun t => t / 2)
    (a := 0) (b := ε) contDiff_id (contDiff_id.div_const 2) (fun t => by simp) (fun t => by simp)
    h0 (by simpa using h0)
  have hd (t : ℝ) :
      HasDerivAt (fun s => 1 / 2 - ε / 4 * (k s)⁻¹) (ε / 4 * (deriv k t / k t ^ 2)) t :=
    ((((hk.differentiable (by simp) t).hasDerivAt.inv (hk0 t).ne').const_mul (ε / 4)).const_sub
      (1 / 2)).congr_deriv (by ring)
  obtain ⟨m, hm, hm', hml, hmr⟩ := exists_smooth_increasing_glue (f := l)
    (g := fun t => 1 / 2 - ε / 4 * (k t)⁻¹) (a := 1 - ε) (b := 2) hl
    (contDiff_const.sub (contDiff_const.mul (hk.inv fun t => (hk0 t).ne'))) hl' (fun t => by
      have := hk' t
      have := hk0 t
      rw [(hd t).deriv]
      positivity) (by linarith) (by
      rw [hlr _ (by linarith), hkr 2 le_rfl]
      norm_num
      linarith)
  refine ⟨m, hm, hm', fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [hml _ (by linarith), hll _ ht, id]
  · rw [hml _ ht.2, hlr _ ht.1]
  · rw [hmr _ ht, hkr _ ht]

namespace IsEarlyTime

variable {ε : ℝ} {l r : ℝ → ℝ}

/-- The first part of the composite takes the times before `1 / 2`. -/
theorem range_eq (hl : IsEarlyTime ε l) (hε : 0 < ε) : range l = Iio (1 / 2) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, rfl⟩
    refine ((strictMono_of_deriv_pos hl.deriv_pos).monotone (le_max_left t 2)).trans_lt ?_
    have h1 : 0 < max t 2 - 1 := by linarith [le_max_right t 2]
    have h2 : 0 < ε / 4 * (max t 2 - 1)⁻¹ := by positivity
    rw [hl.eq_end (le_max_right t 2)]
    linarith
  · have hy' : 0 < 1 / 2 - y := sub_pos.2 hy
    refine mem_range_of_exists_le_of_exists_ge hl.contDiff.continuous ⟨min y 0, ?_⟩
      ⟨max 2 (1 + ε / 4 / (1 / 2 - y)), ?_⟩
    · rw [hl.eq_self (min_le_right _ _)]
      exact min_le_left _ _
    · set t := max 2 (1 + ε / 4 / (1 / 2 - y))
      have h1 : ε / 4 / (1 / 2 - y) ≤ t - 1 := by
        linarith [le_max_right 2 (1 + ε / 4 / (1 / 2 - y))]
      have h2 : 0 < t - 1 := by linarith [le_max_left 2 (1 + ε / 4 / (1 / 2 - y))]
      have h3 : ε / 4 * (t - 1)⁻¹ ≤ 1 / 2 - y := by
        rw [← div_eq_mul_inv, div_le_comm₀ h2 hy']
        exact h1
      rw [hl.eq_end (le_max_left _ _)]
      linarith

section Late

variable (hr : IsEarlyTime ε fun t => 1 - r (1 - t))
include hr

theorem contDiff_late : ContDiff ℝ ∞ r := by
  have h1 := contDiff_const (c := (1 : ℝ)).sub
    (hr.contDiff.comp (contDiff_const (c := (1 : ℝ)).sub contDiff_id))
  simpa [Function.comp_def] using h1

theorem deriv_late_pos (t : ℝ) : 0 < deriv r t := by
  have h1 := hr.deriv_pos (1 - t)
  rwa [deriv_const_sub, deriv_comp_const_sub, neg_neg, sub_sub_cancel] at h1

theorem late_eq_self {t : ℝ} (ht : 1 ≤ t) : r t = t := by
  have h1 := hr.eq_self (sub_nonpos.2 ht)
  rw [sub_sub_cancel] at h1
  linarith

theorem late_eq_half {t : ℝ} (ht : t ∈ Icc ε (1 - ε)) : r t = (1 + t) / 2 := by
  have h1 := hr.eq_half (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [sub_sub_cancel] at h1
  linarith

/-- The second part of the composite takes the times after `1 / 2`. -/
theorem range_late (hε : 0 < ε) : range r = Ioi (1 / 2) := by
  ext y
  have h1 : 1 - y ∈ range (fun t => 1 - r (1 - t)) ↔ y ∈ range r :=
    ⟨fun ⟨t, ht⟩ => ⟨1 - t, sub_right_injective ht⟩, fun ⟨t, ht⟩ => ⟨1 - t, by simp [ht]⟩⟩
  rw [← h1, hr.range_eq hε, mem_Iio, mem_Ioi]
  constructor <;> intro <;> linarith

end Late

end IsEarlyTime

end FurtherProofs.FoamMaps

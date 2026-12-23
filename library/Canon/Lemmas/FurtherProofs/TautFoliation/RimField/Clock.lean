/-
A function on a box that falls along climbing curves.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A function that falls along climbing curves

In a box of three-space we consider curves that climb steeply and that are vertical in a slab.  A
function is given which falls along such a curve as long as the curve does not meet the support of
a function `ρ`, and which is large at the bottom, at the sides and above the slab, if every vertical
segment through the slab meets the support.

## Main definitions

* `RimField.wall`: the function.

## Main results

* `RimField.eventually_wall_lt`: it falls along climbing curves;
* `RimField.exists_forall_wall`: where it is large.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The function that falls along climbing curves. -/
def wall (L a b : ℝ) (ρ : Space → ℝ) (y : Space) : ℝ :=
  b - y 2 + L * ((∫ s in a..max a (y 2), ρ !₂[y 0, y 1, s]) +
    max 0 (max |y 0| |y 1| - 1 - (y 2 + 1) / 16) + max 0 (-1 - y 2))

variable {L a b : ℝ} {ρ : Space → ℝ}

theorem continuous_wall (L a b : ℝ) (hρ : Continuous ρ) : Continuous (wall L a b ρ) := by
  have h : Continuous fun y : Space => ∫ s in a..max a (y 2), ρ !₂[y 0, y 1, s] :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (y : Space) s => ρ !₂[y 0, y 1, s]) (hρ.comp (by fun_prop)) (by fun_prop)
  unfold wall
  fun_prop

/-- In the inner part of the box the function is small. -/
theorem wall_lt (ha : 2 < a) (hb : b < 3) {y : Space} (hy : ∀ j, |y j| < 1) :
    wall L a b ρ y < 4 := by
  have h2 := abs_lt.1 (hy 2)
  have h3 : max |y 0| |y 1| < 1 := max_lt (hy 0) (hy 1)
  rw [wall, max_eq_left (by linarith), intervalIntegral.integral_same, max_eq_left (by linarith),
    max_eq_left (by linarith)]
  linarith

/-- **The function falls along climbing curves** that are vertical in the slab, off the support of
`ρ`. -/
theorem eventually_wall_lt (hL : 0 ≤ L) (hρ : Continuous ρ) {c u : ℝ → Space}
    (hc : ∀ᶠ τ in 𝓝 0, HasDerivAt c (u τ) τ)
    (hu : ∀ᶠ τ in 𝓝 0, 0 < u τ 2 ∧ 16 * |u τ 0| ≤ u τ 2 ∧ 16 * |u τ 1| ≤ u τ 2)
    (hslab : ∀ᶠ τ in 𝓝 0, c τ 2 ∈ Ioo a b → u τ 0 = 0 ∧ u τ 1 = 0)
    (hoff : ∀ᶠ τ in 𝓝[≥] 0, ρ (c τ) = 0) (h0 : c 0 2 < b) :
    ∀ᶠ τ in 𝓝[>] 0, wall L a b ρ (c τ) < wall L a b ρ (c 0) := by
  have hcont : ContinuousAt (fun τ => c τ 2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
      hc.self_of_nhds.continuousAt
  have hb : ∀ᶠ τ in 𝓝 0, c τ 2 < b := hcont.eventually_lt continuousAt_const h0
  have ha : ∀ᶠ τ in 𝓝 0, c 0 2 < a → c τ 2 < a := by
    by_cases h : c 0 2 < a
    · filter_upwards [hcont.eventually_lt continuousAt_const h] with τ hτ _ using hτ
    · exact .of_forall fun τ h' => absurd h' h
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 (hc.and (hu.and (hslab.and (hb.and ha))))
  obtain ⟨η', hη', h2⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hoff
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη hη')] with τ hτ
  have h1' : ∀ ξ ∈ Icc 0 τ, dist ξ 0 < η := fun ξ hξ => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
    exact hξ.2.trans_lt (hτ.2.trans_le (min_le_left _ _))
  -- the mean value theorem
  have hmv : ∀ (l : Space →L[ℝ] ℝ) (σ : ℝ), σ ∈ Ioc 0 τ →
      ∃ ξ ∈ Ioo 0 σ, l (c σ) - l (c 0) = σ * l (u ξ) := fun l σ hσ => by
    obtain ⟨ξ, hξ, h3⟩ := exists_hasDerivAt_eq_slope (fun ξ => l (c ξ)) (fun ξ => l (u ξ)) hσ.1
      (fun ξ hξ => (l.continuous.continuousAt.comp
        (h1 (h1' ξ ⟨hξ.1, hξ.2.trans hσ.2⟩)).1.continuousAt).continuousWithinAt)
      fun ξ hξ => l.hasFDerivAt.comp_hasDerivAt ξ (h1 (h1' ξ ⟨hξ.1.le, hξ.2.le.trans hσ.2⟩)).1
    refine ⟨ξ, hξ, ?_⟩
    rw [h3, sub_zero, mul_div_cancel₀ _ hσ.1.ne']
  have hup : ∀ σ ∈ Ioc 0 τ, c 0 2 < c σ 2 := fun σ hσ => by
    obtain ⟨ξ, hξ, h3⟩ := hmv (EuclideanSpace.proj 2) σ hσ
    have h4 := mul_pos hσ.1 (h1 (h1' ξ ⟨hξ.1.le, hξ.2.le.trans hσ.2⟩)).2.1.1
    simp only [PiLp.proj_apply] at h3
    linarith
  have hside : ∀ j, (∀ ξ ∈ Ioo 0 τ, 16 * |u ξ j| ≤ u ξ 2) →
      |c τ j| - |c 0 j| ≤ (c τ 2 - c 0 2) / 16 := fun j hj => by
    obtain ⟨ξ, hξ, h3⟩ := hmv (EuclideanSpace.proj 2 - (16 : ℝ) • EuclideanSpace.proj j) τ
      ⟨hτ.1, le_rfl⟩
    obtain ⟨ζ, hζ, h4⟩ := hmv (EuclideanSpace.proj 2 + (16 : ℝ) • EuclideanSpace.proj j) τ
      ⟨hτ.1, le_rfl⟩
    have h5 : 0 ≤ u ξ 2 - 16 * u ξ j := by linarith [hj ξ hξ, le_abs_self (u ξ j)]
    have h6 : 0 ≤ u ζ 2 + 16 * u ζ j := by linarith [hj ζ hζ, neg_abs_le (u ζ j)]
    have h7 := mul_nonneg hτ.1.le h5
    have h8 := mul_nonneg hτ.1.le h6
    simp only [sub_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul] at h3 h4
    have h9 := abs_sub_abs_le_abs_sub (c τ j) (c 0 j)
    have h10 : |c τ j - c 0 j| ≤ (c τ 2 - c 0 2) / 16 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hτ0 := hup τ ⟨hτ.1, le_rfl⟩
  -- the support is not met
  have hint : ∫ s in a..max a (c τ 2), ρ !₂[c τ 0, c τ 1, s] =
      ∫ s in a..max a (c 0 2), ρ !₂[c 0 0, c 0 1, s] := by
    rcases lt_or_ge (c 0 2) a with h3 | h3
    · rw [max_eq_left h3.le, max_eq_left ((h1 (h1' τ ⟨hτ.1.le, le_rfl⟩)).2.2.2.2 h3).le,
        intervalIntegral.integral_same, intervalIntegral.integral_same]
    · have hconst : ∀ σ ∈ Icc 0 τ, c σ 0 = c 0 0 ∧ c σ 1 = c 0 1 := fun σ hσ => by
        rcases hσ.1.eq_or_lt with rfl | hσ0
        · exact ⟨rfl, rfl⟩
        have h4 : ∀ ξ ∈ Ioo 0 σ, u ξ 0 = 0 ∧ u ξ 1 = 0 := fun ξ hξ => by
          have h5 := h1 (h1' ξ ⟨hξ.1.le, hξ.2.le.trans hσ.2⟩)
          exact h5.2.2.1 ⟨h3.trans_lt (hup ξ ⟨hξ.1, hξ.2.le.trans hσ.2⟩), h5.2.2.2.1⟩
        constructor
        · obtain ⟨ξ, hξ, h5⟩ := hmv (EuclideanSpace.proj 0) σ ⟨hσ0, hσ.2⟩
          simpa [(h4 ξ hξ).1, sub_eq_zero] using h5
        · obtain ⟨ξ, hξ, h5⟩ := hmv (EuclideanSpace.proj 1) σ ⟨hσ0, hσ.2⟩
          simpa [(h4 ξ hξ).2, sub_eq_zero] using h5
      have hzero : ∫ s in c 0 2..c τ 2, ρ !₂[c 0 0, c 0 1, s] = 0 := by
        refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs => ?_)
        rw [uIoc_of_le hτ0.le] at hs
        obtain ⟨σ, hσ, rfl⟩ := intermediate_value_Icc hτ.1.le (f := fun σ => c σ 2)
          (fun ξ hξ => ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
            (h1 (h1' ξ hξ)).1.continuousAt).continuousWithinAt) ⟨hs.1.le, hs.2⟩
        have h4 : (!₂[c 0 0, c 0 1, c σ 2] : Space) = c σ := by
          ext l
          fin_cases l
          · exact (hconst σ hσ).1.symm
          · exact (hconst σ hσ).2.symm
          · rfl
        rw [h4]
        exact h2 ⟨hσ.1, hσ.2.trans_lt (hτ.2.trans_le (min_le_right _ _))⟩
      have hi : ∀ p q : ℝ, IntervalIntegrable (fun s => ρ !₂[c 0 0, c 0 1, s]) volume p q :=
        fun p q => (hρ.comp (by fun_prop)).intervalIntegrable p q
      rw [(hconst τ ⟨hτ.1.le, le_rfl⟩).1, (hconst τ ⟨hτ.1.le, le_rfl⟩).2, max_eq_right h3,
        max_eq_right (h3.trans hτ0.le), ← intervalIntegral.integral_add_adjacent_intervals
          (hi a (c 0 2)) (hi _ _), hzero, add_zero]
  have hs0 := hside 0 fun ξ hξ => (h1 (h1' ξ ⟨hξ.1.le, hξ.2.le⟩)).2.1.2.1
  have hs1 := hside 1 fun ξ hξ => (h1 (h1' ξ ⟨hξ.1.le, hξ.2.le⟩)).2.1.2.2
  have h3 : max 0 (max |c τ 0| |c τ 1| - 1 - (c τ 2 + 1) / 16) ≤
      max 0 (max |c 0 0| |c 0 1| - 1 - (c 0 2 + 1) / 16) := by
    refine max_le_max le_rfl ?_
    have h4 : max |c τ 0| |c τ 1| ≤ max |c 0 0| |c 0 1| + (c τ 2 - c 0 2) / 16 :=
      max_le (by linarith [le_max_left |c 0 0| |c 0 1|])
        (by linarith [le_max_right |c 0 0| |c 0 1|])
    linarith
  have h4 : max 0 (-1 - c τ 2) ≤ max 0 (-1 - c 0 2) := max_le_max le_rfl (by linarith)
  rw [wall, wall, hint]
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right h3
    (∫ s in a..max a (c 0 2), ρ !₂[c 0 0, c 0 1, s])) h4) hL
  linarith

/-- **The function is large near the bottom, the sides and the top of the box**, if every vertical
segment through the slab meets the support of `ρ`. -/
theorem exists_forall_wall (hρ : Continuous ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (ha : 2 < a) (hab : a < b)
    (hb : b < 3) (hit : ∀ p q : ℝ, |p| < 2 → |q| < 2 → ∃ s ∈ Ioo a b, 0 < ρ !₂[p, q, s]) :
    ∃ L, 0 ≤ L ∧ ∀ y : Space, |y 0| ≤ 3 → |y 1| ≤ 3 → |y 2| ≤ 4 → wall L a b ρ y < 5 →
      |y 0| < 3 / 2 ∧ |y 1| < 3 / 2 ∧ y 2 ∈ Ioo (-2) b := by
  set F : ℝ × ℝ → ℝ := fun p => ∫ s in a..b, ρ !₂[p.1, p.2, s]
  have hF : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) s => ρ !₂[p.1, p.2, s]) (hρ.comp (by fun_prop)) a b
  obtain ⟨m, hm, hmin⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) (3 / 2))).exists_forall_le' (a := 0)
    hF.continuousOn fun p hp => by
      have h1 := norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 hp)
      obtain ⟨s, hs, hpos⟩ := hit p.1 p.2 (h1.1.trans_lt (by norm_num))
        (h1.2.trans_lt (by norm_num))
      exact intervalIntegral.integral_pos hab (hρ.comp (by fun_prop)).continuousOn
        (fun _ _ => hρ0 _) ⟨s, Ioo_subset_Icc_self hs, hpos⟩
  refine ⟨max 40 (7 / m), by positivity, fun y h0 h1 h2 hy => ?_⟩
  have hL : 40 ≤ max 40 (7 / m) := le_max_left _ _
  have hLm : 7 ≤ max 40 (7 / m) * m := (div_le_iff₀ hm).1 (le_max_right _ _)
  set L := max 40 (7 / m)
  have hI : 0 ≤ ∫ s in a..max a (y 2), ρ !₂[y 0, y 1, s] :=
    intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ => hρ0 _
  have hS := le_max_left 0 (max |y 0| |y 1| - 1 - (y 2 + 1) / 16)
  have hS' := le_max_right 0 (max |y 0| |y 1| - 1 - (y 2 + 1) / 16)
  have hB := le_max_left 0 (-1 - y 2)
  have hB' := le_max_right 0 (-1 - y 2)
  have h2' := abs_le.1 h2
  rw [wall] at hy
  have hside : max |y 0| |y 1| < 3 / 2 := by
    by_contra! h3
    nlinarith
  have hy0 := (le_max_left |y 0| |y 1|).trans_lt hside
  have hy1 := (le_max_right |y 0| |y 1|).trans_lt hside
  refine ⟨hy0, hy1, ?_, ?_⟩
  · by_contra! h3
    nlinarith
  · by_contra! h3
    have h4 := hmin (y 0, y 1) (mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨hy0.le, hy1.le⟩))
    have h5 : F (y 0, y 1) ≤ ∫ s in a..max a (y 2), ρ !₂[y 0, y 1, s] :=
      intervalIntegral.integral_mono_interval le_rfl hab.le (h3.trans (le_max_right _ _))
        (ae_of_all _ fun _ => hρ0 _) ((hρ.comp (by fun_prop)).intervalIntegrable _ _)
    nlinarith

end FurtherProofs.TautFoliation.RimField

end

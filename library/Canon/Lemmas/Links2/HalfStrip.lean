/-
The exponential map of a half strip, and the boundary of a punctured region.
-/
import Canon.Lemmas.HeegaardFloer.StripMap
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The half strip and the half plane

The map `z ↦ e^{iπz}` sends the half strip `0 ≤ Re z ≤ 1`, `0 ≤ Im z` to the upper half of the unit
disk without the origin.  Removing points of its boundary does not change the boundary of a closed
region.

## Main results

* `Published2.Links.HalfStrip.frontier_diff_eq`: the boundary of a punctured region.
* `Published2.Links.HalfStrip.injOn_exp`: `z ↦ e^{iπz}` is injective on the strip.
* `Published2.Links.HalfStrip.im_exp_eq_zero_iff`: it sends the two edges, and nothing else, to real
  numbers.
* `Published2.Links.HalfStrip.tendsto_exp`: it tends to zero at the end of the strip.
* `Published2.Links.HalfStrip.injOn_stripMap`,
  `Published2.Links.HalfStrip.norm_stripMap_eq_one_iff`,
  `Published2.Links.HalfStrip.tendsto_stripMap`: the same for the map of the strip onto the disk.
-/

open Complex Filter Set Topology

open scoped Real

namespace Published2.Links.HalfStrip

/-- A closed region that is the closure of its interior keeps its boundary when points of the
boundary are removed from it. -/
theorem frontier_diff_eq {X : Type*} [TopologicalSpace X] {C F : Set X}
    (hC : closure (interior C) = C) (hF : Disjoint (interior C) F) :
    frontier (C \ F) = frontier C := by
  have hi : interior (C \ F) = interior C :=
    (interior_mono sdiff_subset).antisymm
      (interior_maximal (subset_sdiff.2 ⟨interior_subset, hF⟩) isOpen_interior)
  have hc : closure (C \ F) = closure C := by
    refine (closure_mono sdiff_subset).antisymm ?_
    calc closure C = closure (interior (C \ F)) := by rw [hi, hC, ← hC, closure_closure]
      _ ⊆ closure (C \ F) := closure_mono interior_subset
  rw [frontier, frontier, hi, hc]

/-- The boundary of the closed upper half plane without the origin is the real line. -/
theorem mem_frontier_halfPlane_iff {z : ℂ} :
    z ∈ frontier ({z : ℂ | 0 ≤ z.im} \ {0}) ↔ z.im = 0 := by
  rw [frontier_diff_eq, frontier_setOfPred_le_im]
  · rfl
  · rw [interior_setOfPred_le_im, closure_setOfPred_lt_im]
  · simp [interior_setOfPred_le_im]

/-- The map `z ↦ e^{iπz}` is injective on the strip. -/
theorem injOn_exp {S : Set ℂ} (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) :
    InjOn (fun z => cexp (π * I * z)) S := by
  intro z hz w hw h
  have key : ∀ z ∈ S, -π < (π * I * z).im ∧ (π * I * z).im ≤ π := fun z hz => by
    have h := hS z hz
    have him : (π * I * z).im = π * z.re := by simp
    rw [him]
    constructor <;> nlinarith [Real.pi_pos, h.1, h.2]
  have := exp_inj_of_neg_pi_lt_of_le_pi (key z hz).1 (key z hz).2 (key w hw).1 (key w hw).2 h
  exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) this

/-- The map `z ↦ e^{iπz}` sends the strip to the closed upper half plane. -/
theorem im_exp_nonneg {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) : 0 ≤ (cexp (π * I * z)).im := by
  rw [HeegaardFloer.im_exp_pi_I_mul]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hz.1) (by nlinarith [Real.pi_pos, hz.2]))

/-- Of the points of the strip exactly those on the two edges are sent to real numbers. -/
theorem im_exp_eq_zero_iff {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    (cexp (π * I * z)).im = 0 ↔ z.re = 0 ∨ z.re = 1 := by
  rw [HeegaardFloer.im_exp_pi_I_mul, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro h
    by_contra! hne
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne hz.1 hne.1.symm))
      (by nlinarith [Real.pi_pos, lt_of_le_of_ne hz.2 hne.2])).ne' h
  · rintro (h | h) <;> simp [h]

/-- At the end of the strip `e^{iπz}` tends to zero. -/
theorem tendsto_exp : Tendsto (fun z : ℂ => cexp (π * I * z)) (comap im atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun z : ℂ => ‖cexp (π * I * z)‖) = (fun t : ℝ => Real.exp (-(π * t))) ∘ im := by
    funext z
    simp [norm_exp]
  rw [h]
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop Real.pi_pos)).comp tendsto_comap

/-- The boundary of the closed unit disk without some points of the circle is the circle. -/
theorem mem_frontier_disk_iff {F : Set ℂ} (hF : ∀ w ∈ F, ‖w‖ = 1) {z : ℂ} :
    z ∈ frontier (Metric.closedBall (0 : ℂ) 1 \ F) ↔ ‖z‖ = 1 := by
  rw [frontier_diff_eq, frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
  · rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  · rw [interior_closedBall _ one_ne_zero, disjoint_left]
    intro w hw hw'
    rw [mem_ball_zero_iff, hF w hw'] at hw
    exact lt_irrefl _ hw

/-- The map of the strip onto the disk is injective. -/
theorem injOn_stripMap {S : Set ℂ} (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) :
    InjOn HeegaardFloer.stripMap S := fun z hz w hw h => injOn_exp hS hz hw <| by
  have hz' := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (hS z hz).1 (hS z hz).2
  have hw' := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (hS w hw).1 (hS w hw).2
  change cexp (π * I * z) = cexp (π * I * w)
  rw [← HeegaardFloer.halfPlanePoint_stripMap hz', h, HeegaardFloer.halfPlanePoint_stripMap hw']

/-- Of the points of the strip exactly those on the two edges are sent to the circle. -/
theorem norm_stripMap_eq_one_iff {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    ‖HeegaardFloer.stripMap z‖ = 1 ↔ z.re = 0 ∨ z.re = 1 := by
  constructor
  · intro h
    by_contra! hne
    exact (HeegaardFloer.norm_stripMap_lt (lt_of_le_of_ne hz.1 hne.1.symm)
      (lt_of_le_of_ne hz.2 hne.2)).ne h
  · rintro (h | h)
    · exact HeegaardFloer.norm_stripMap_of_re_eq_zero h
    · exact HeegaardFloer.norm_stripMap_of_re_eq_one h

/-- Turning the strip by half a turn turns the disk by half a turn. -/
theorem stripMap_one_sub (z : ℂ) : HeegaardFloer.stripMap (1 - z) = -HeegaardFloer.stripMap z := by
  have h : cexp (π * I * (1 - z)) = -(cexp (π * I * z))⁻¹ := by
    rw [mul_sub, mul_one, exp_sub, exp_pi_mul_I, neg_div, one_div]
  have hE : cexp (π * I * z) ≠ 0 := exp_ne_zero _
  rw [HeegaardFloer.stripMap, HeegaardFloer.stripMap, h]
  generalize cexp (π * I * z) = E at hE
  by_cases h1 : E + I = 0
  · have h2 : E = -I := by linear_combination h1
    simp [h2]
  · have h2 : -E⁻¹ + I ≠ 0 := fun h3 => h1 <| by
      have : -1 + I * E = 0 := by
        have := congrArg (· * E) h3
        simpa [add_mul, hE] using this
      linear_combination (-I) * this + E * I_mul_I
    have h3 : E * E⁻¹ = 1 := mul_inv_cancel₀ hE
    rw [← neg_div, div_eq_div_iff h2 h1]
    linear_combination (2 * I) * h3 + (2 * I) * I_mul_I

/-- At the end of the strip its image in the disk tends to `i`. -/
theorem tendsto_stripMap : Tendsto HeegaardFloer.stripMap (comap im atTop) (𝓝 I) := by
  have hc : ContinuousAt (fun E : ℂ => -I * (E - I) / (E + I)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h := hc.tendsto.comp tendsto_exp
  have hval : -I * ((0 : ℂ) - I) / (0 + I) = I := by
    rw [div_eq_iff (by simp)]
    ring
  rwa [hval] at h

end Published2.Links.HalfStrip

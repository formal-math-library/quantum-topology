/-
The integral of the squared sine over a half turn, over a box.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CircleMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The integral over a half turn

## Main results

* `FurtherProofs.PropertyP.lintegral_turnDensity`: the integral over an interval.
* `FurtherProofs.PropertyP.lintegral_turnBox`: the integral over a box.
-/

open scoped ENNReal Topology
open Set Real MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The density of the area which a half turn sweeps. -/
def turnDensity (r : ℝ) : ℝ := π * deriv turns r * sin (π * turns r) ^ 2

theorem continuous_turnDensity : Continuous turnDensity :=
  (continuous_const.mul (contDiff_turns.continuous_deriv (by simp))).mul
    ((continuous_sin.comp (continuous_const.mul contDiff_turns.continuous)).pow 2)

theorem monotoneOn_turns : MonotoneOn turns (Icc (1 / 8) (7 / 8)) := fun x hx y hy hxy => by
  have h : ∀ z ∈ Icc (1 / 8 : ℝ) (7 / 8), turns z = smoothTransition (4 * z - 3 / 2) :=
    fun z hz => by
      rw [turns_eq (q := 1) (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2])]
      norm_num
      congr 1
      ring
  rw [h x hx, h y hy]
  exact smoothTransition.monotone (by linarith)

theorem turnDensity_nonneg {r : ℝ} (hr : r ∈ Ioo (1 / 8 : ℝ) (7 / 8)) : 0 ≤ turnDensity r := by
  have h1 : 0 ≤ deriv turns r := by
    rw [← derivWithin_of_isOpen isOpen_Ioo hr]
    exact (monotoneOn_turns.mono Ioo_subset_Icc_self).derivWithin_nonneg
  unfold turnDensity
  positivity

/-- **The integral over an interval.** -/
theorem lintegral_turnDensity :
    ∫⁻ r in Icc (3 / 8 : ℝ) (5 / 8), ENNReal.ofReal (turnDensity r) = ENNReal.ofReal (π / 2) := by
  have h1 : turns (5 / 8) = 1 := by
    have h2 := turns_add_int (-(3 / 8)) 1
    rw [turns_eq_zero (y := -(3 / 8)) (by norm_num [abs_le]),
      show -(3 / 8 : ℝ) + ((1 : ℤ) : ℝ) = 5 / 8 by norm_num] at h2
    simpa using h2
  have hd : ∀ r ∈ uIcc (3 / 8 : ℝ) (5 / 8), HasDerivAt
      (fun r => (π * turns r - sin (π * turns r) * cos (π * turns r)) / 2) (turnDensity r) r :=
    fun r _ => by
      have h3 := ((contDiff_turns.differentiable (by simp) r).hasDerivAt).const_mul π
      refine ((h3.sub (h3.sin.mul h3.cos)).div_const 2).congr_deriv ?_
      have := sin_sq_add_cos_sq (π * turns r)
      unfold turnDensity
      linear_combination (-(π * deriv turns r) / 2) * this
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_turnDensity.intervalIntegrable _ _)
  rw [h1, turns_eq_zero (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc] at h2
  rw [← ofReal_integral_eq_lintegral_ofReal continuous_turnDensity.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr => turnDensity_nonneg
      ⟨by linarith [hr.1], by linarith [hr.2]⟩), h2]
  simp

/-- The box over which the turn takes place. -/
def turnBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, x i ∈ Icc ((![0, 3 / 8, 0] : Fin 3 → ℝ) i) ((![1, 5 / 8, 1] : Fin 3 → ℝ) i)}

theorem convex_turnBox : Convex ℝ turnBox := fun _ hx _ hy _ _ ha hb hab i =>
  convex_Icc _ _ (hx i) (hy i) ha hb hab

theorem isCompact_turnBox : IsCompact turnBox := by
  have h1 := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i => isCompact_Icc (a := (![0, 3 / 8, 0] : Fin 3 → ℝ) i)
      (b := (![1, 5 / 8, 1] : Fin 3 → ℝ) i))
  convert h1 using 1
  exact ext fun x => ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩

/-- **The integral over a box** of a function of one coordinate. -/
theorem lintegral_turnBox {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in turnBox, φ (x 1) = ∫⁻ r in Icc (3 / 8 : ℝ) (5 / 8), φ r := by
  set s : Fin 3 → Set ℝ := fun i => Icc ((![0, 3 / 8, 0] : Fin 3 → ℝ) i)
    ((![1, 5 / 8, 1] : Fin 3 → ℝ) i) with hs
  have h1 : turnBox = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' univ.pi s :=
    ext fun x => ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  have hsm : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi fun i => measurableSet_Icc
  have hφ1 : Measurable fun y : Fin 3 → ℝ => φ (y 1) := hφ.comp (measurable_pi_apply 1)
  calc ∫⁻ x in turnBox, φ (x 1)
      = ∫⁻ y in univ.pi s, φ (y 1) := by
        rw [h1]
        exact (PiLp.volume_preserving_ofLp (Fin 3)).setLIntegral_comp_preimage hsm hφ1
    _ = ∫⁻ y, φ (y 1) ∂Measure.pi fun i => volume.restrict (s i) := by
        rw [volume_pi, Measure.restrict_pi_pi]
    _ = _ := by
        have h2 := Measure.pi_map_eval (μ := fun i => (volume : Measure ℝ).restrict (s i)) 1
        have h3 : ∏ j ∈ Finset.univ.erase (1 : Fin 3), (volume : Measure ℝ).restrict (s j) univ =
            1 := by
          rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from rfl]
          simp [hs]
        rw [h3, one_smul] at h2
        rw [← lintegral_map hφ (measurable_pi_apply 1)]
        exact congrArg (fun μ : Measure ℝ => ∫⁻ r, φ r ∂μ) h2

end FurtherProofs.PropertyP

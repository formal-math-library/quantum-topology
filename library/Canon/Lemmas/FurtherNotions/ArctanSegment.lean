/-
A path between two real numbers on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Forms
import Canon.Lemmas.FurtherNotions.IteratedIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The path from `a` to `b` on the curve `u = i arctan s²`, `v = -2i arctan s`

## Main definitions

* `FurtherNotions.ArctanSegment.segment`: the path from the real number `a` to `b`.
* `FurtherNotions.ArctanSegment.power`: the forms `s^k ds`, of which the forms of the curve are made.

## Main results

* `FurtherNotions.ArctanSegment.integral_power`: their integrals.
* `FurtherNotions.ArctanSegment.integral_form_zero_three`,
  `FurtherNotions.ArctanSegment.integral_form_one_one`: the integrals of the first forms of the curve.
-/

noncomputable section

open Set TopologicalRecursion
open scoped Manifold OnePoint Real

namespace FurtherNotions.ArctanSegment

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The path from `a` to `b`. -/
def segment (a b t : ℝ) : OnePoint ℂ := ((a + t * (b - a) : ℝ) : ℂ)

/-- The branch of `v` along it. -/
def branch (a b t : ℝ) : ℂ := (π / 2 - 2 * Real.arctan (a + t * (b - a)) : ℝ) * Complex.I

/-- The one-form `s^k ds` of the plane. -/
def power (k : ℤ) (q : OnePoint ℂ) : ℂ := q.elim 0 fun s => s ^ k

/-- The velocity of the path. -/
theorem velocity_segment (a b t : ℝ) : velocity (segment a b) t = (b - a : ℝ) := by
  have h : extChartAt 𝓘(ℂ) (segment a b t) ∘ segment a b =
      fun t : ℝ => ((a + t * (b - a) : ℝ) : ℂ) := funext fun r => chartZero_coe _
  have h1 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  rw [velocity, h, h1.ofReal_comp.deriv]

/-- The path stays between positive numbers. -/
theorem segment_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < a + t * (b - a) := by
  nlinarith [ht.1, ht.2, mul_nonneg ht.1 hb.le, mul_nonneg (sub_nonneg.2 ht.2) ha.le]

/-- The form `s^k ds` along the path. -/
theorem power_segment (k : ℤ) (a b t : ℝ) : power k (segment a b t) * velocity (segment a b) t =
    ((a + t * (b - a)) ^ k * (b - a) : ℝ) := by
  rw [velocity_segment, Complex.ofReal_mul, Complex.ofReal_zpow]
  rfl

/-- Its coefficient is continuous. -/
theorem continuousOn_zpow (k : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ => (a + t * (b - a)) ^ k * (b - a)) (uIcc 0 1) := fun t ht => by
  rw [uIcc_of_le zero_le_one] at ht
  have h := (segment_pos ha hb ht).ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact Or.inl h))

/-- It can be integrated. -/
theorem intervalIntegrable_power (k : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => power k (segment a b t) * velocity (segment a b) t)
      MeasureTheory.volume 0 1 := by
  simp only [power_segment]
  exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_zpow k ha hb)).intervalIntegrable

/-- Its integral. -/
theorem integral_power {k : ℤ} (hk : k ≠ -1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, power k (segment a b t) * velocity (segment a b) t =
      ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1) : ℝ) := by
  have hk' : (k + 1 : ℝ) ≠ 0 := by exact_mod_cast fun h => hk (by omega)
  simp only [power_segment]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (a + t * (b - a)) ^ (k + 1) / (k + 1)) (fun t ht => ?_)
      (continuousOn_zpow k ha hb).intervalIntegrable]
  · simp only [one_mul, add_sub_cancel, zero_mul, add_zero, sub_div]
  · rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    refine (((hasDerivAt_zpow (k + 1) _ (Or.inl (segment_pos ha hb ht).ne')).comp t h1).div_const
      (k + 1 : ℝ)).congr_deriv ?_
    push_cast
    rw [add_sub_cancel_right, mul_assoc, mul_div_cancel_left₀ _ hk']

/-- The form `ω^0_3` on the path. -/
theorem form_zero_three {q : Fin 3 → OnePoint ℂ} (hq : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ q i = s) :
    ArctanCurve.curve.form 0 3 q = (∏ i, power (-2) (q i) - ∏ i, power 0 (q i)) / 4 := by
  choose s hs hqs using hq
  rw [funext hqs, ArctanCurve.form_zero_three hs]
  simp [power]

/-- The form `ω^1_1` on the path. -/
theorem form_one_one {q : OnePoint ℂ} (hq : ∃ s : ℂ, s ≠ 0 ∧ q = s) :
    ArctanCurve.curve.form 1 1 (fun _ => q) =
      (power (-4) q + power (-2) q / 3 - power 2 q - power 0 q / 3) / 32 := by
  obtain ⟨s, hs, rfl⟩ := hq
  rw [ArctanCurve.form_one_one hs]
  show _ = (s ^ (-4 : ℤ) + s ^ (-2 : ℤ) / 3 - s ^ (2 : ℤ) - s ^ (0 : ℤ) / 3) / 32
  rw [zpow_neg, zpow_neg, zpow_zero]
  norm_cast
  ring

variable {I : (n : ℕ) → (Fin n → ℝ → OnePoint ℂ) → ((Fin n → OnePoint ℂ) → ℂ) → ℂ}
  (hI : IsIterated I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include hI ha hb

/-- The integral of `ω^0_3` over the path. -/
theorem integral_form_zero_three : I 3 (fun _ => segment a b) (ArctanCurve.curve.form 0 3) =
    (((a⁻¹ - b⁻¹) ^ 3 - (b - a) ^ 3) / 4 : ℝ) := by
  have h : ∀ k : ℤ, k ≠ -1 → integralAlong (power k) (segment a b) =
      ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1) : ℝ) := fun k hk => integral_power hk ha hb
  refine (hI.eq_sum (φ := ![power (-2), power 0]) (k := ![1 / 4, -1 / 4]) (fun i _ => ?_)
    fun q hq => ?_).trans ?_
  · fin_cases i <;> exact intervalIntegrable_power _ ha hb
  · rw [form_zero_three fun i => ?_]
    · simp
      ring
    · obtain ⟨t, ht, h⟩ := hq i
      exact ⟨_, by exact_mod_cast (segment_pos ha hb ht).ne', h⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, h (-2) (by norm_num), h 0 (by norm_num)]
    norm_num
    ring

/-- The integral of `ω^1_1` over the path. -/
theorem integral_form_one_one : I 1 (fun _ => segment a b) (ArctanCurve.curve.form 1 1) =
    ((a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) := by
  have h : ∀ k : ℤ, k ≠ -1 → integralAlong (power k) (segment a b) =
      ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1) : ℝ) := fun k hk => integral_power hk ha hb
  refine (hI.eq_sum (φ := ![power (-4), power (-2), power 2, power 0])
    (k := ![1 / 32, 1 / 96, -1 / 32, -1 / 96]) (fun i _ => ?_) fun q hq => ?_).trans ?_
  · fin_cases i <;> exact intervalIntegrable_power _ ha hb
  · obtain ⟨t, ht, h⟩ := hq 0
    rw [show q = fun _ => q 0 from funext fun i => congrArg q (Subsingleton.elim i 0),
      form_one_one ⟨_, by exact_mod_cast (segment_pos ha hb ht).ne', h⟩]
    simp [Fin.sum_univ_four]
    ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, h (-4) (by norm_num), h (-2) (by norm_num), h 2 (by norm_num),
      h 0 (by norm_num)]
    norm_num
    ring

end FurtherNotions.ArctanSegment

end

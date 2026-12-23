/-
A path and its image on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherNotions.ArctanSegment

/-!
# A path and its image on the curve `u = i arctan s²`, `v = -2i arctan s`

The inversion `s ↦ 1 / s` inverts both functions of the curve.

## Main results

* `FurtherNotions.ArctanSegment.integral_form_zero_three_pair`,
  `FurtherNotions.ArctanSegment.integral_form_one_one_pair`: the integrals of the first forms, each over
  the path or its image.
* `FurtherNotions.ArctanSegment.du_pair`, `FurtherNotions.ArctanSegment.bergman_pair`: the form `du` and the
  Bergman kernel along both.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint Real

namespace FurtherNotions.ArctanSegment

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The path from `a` to `b` and its image. -/
abbrev pair (a b : ℝ) : Fin 2 → ℝ → OnePoint ℂ := ![segment a b, sphereInv ∘ segment a b]

/-- A point of the image. -/
theorem sphereInv_segment {a b t : ℝ} (h : a + t * (b - a) ≠ 0) :
    sphereInv (segment a b t) = (((a + t * (b - a))⁻¹ : ℝ) : ℂ) := by
  rw [segment, sphereInv_coe_of_ne (Complex.ofReal_ne_zero.2 h), Complex.ofReal_inv]

/-- The velocity of the image. -/
theorem velocity_inv_segment {a b t : ℝ} (h : a + t * (b - a) ≠ 0) :
    velocity (sphereInv ∘ segment a b) t = (-(b - a) / (a + t * (b - a)) ^ 2 : ℝ) := by
  have h1 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  have h2 : extChartAt 𝓘(ℂ) ((sphereInv ∘ segment a b) t) ∘ sphereInv ∘ segment a b =ᶠ[𝓝 t]
      fun t : ℝ => (((a + t * (b - a))⁻¹ : ℝ) : ℂ) := by
    filter_upwards [h1.continuousAt.eventually_ne h] with r hr
    show extChartAt 𝓘(ℂ) (sphereInv (segment a b t)) (sphereInv (segment a b r)) = _
    rw [sphereInv_segment h, sphereInv_segment hr]
    exact chartZero_coe _
  rw [velocity, h2.deriv_eq, (h1.fun_inv h).ofReal_comp.deriv]

/-- The form `s^k ds` along the image. -/
theorem power_inv_segment (k : ℤ) {a b t : ℝ} (h : a + t * (b - a) ≠ 0) :
    power k ((sphereInv ∘ segment a b) t) * velocity (sphereInv ∘ segment a b) t =
      -(power (-k - 2) (segment a b t) * velocity (segment a b) t) := by
  rw [power_segment, velocity_inv_segment h, Function.comp_apply, sphereInv_segment h]
  show (((a + t * (b - a))⁻¹ : ℝ) : ℂ) ^ k * _ = _
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, zpow_sub₀ h, zpow_neg,
    inv_zpow]
  congr 1
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  ring

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

/-- It can be integrated along both. -/
theorem intervalIntegrable_power_pair (k : ℤ) (j : Fin 2) :
    IntervalIntegrable (fun t => power k (pair a b j t) * velocity (pair a b j) t)
      MeasureTheory.volume 0 1 := by
  fin_cases j
  · exact intervalIntegrable_power k ha hb
  · refine (intervalIntegrable_power (-k - 2) ha hb).neg.congr fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact (power_inv_segment k (segment_pos ha hb ⟨ht.1.le, ht.2⟩).ne').symm

/-- Its integrals along both. -/
theorem integral_power_pair {k : ℤ} (hk : k ≠ -1) (j : Fin 2) :
    integralAlong (power k) (pair a b j) =
      ((![b, b⁻¹] j ^ (k + 1) - ![a, a⁻¹] j ^ (k + 1)) / (k + 1) : ℝ) := by
  fin_cases j
  · exact integral_power hk ha hb
  · refine (intervalIntegral.integral_congr fun t ht => ?_).trans
      ((intervalIntegral.integral_neg.trans
        (congrArg Neg.neg (integral_power (k := -k - 2) (by omega) ha hb))).trans ?_)
    · rw [uIcc_of_le zero_le_one] at ht
      exact power_inv_segment k (segment_pos ha hb ht).ne'
    · show _ = (((b⁻¹ ^ (k + 1) - a⁻¹ ^ (k + 1)) / (k + 1) : ℝ) : ℂ)
      rw [← Complex.ofReal_neg, ← div_neg, inv_zpow', inv_zpow', show -k - 2 + 1 = -(k + 1) by ring]
      push_cast
      ring_nf

omit ha hb in
/-- The derivative of `arctan s²` along the path. -/
theorem hasDerivAt_arctan_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan ((a + t * (b - a)) ^ 2))
      (2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4)) t := by
  have h1 : HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  refine (h1.fun_pow 2).arctan.congr_deriv ?_
  rw [← pow_mul]
  norm_num
  ring

/-- The differential of `u` along both. -/
theorem du_pair (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ArctanCurve.curve.du (pair a b j t) * velocity (pair a b j) t = ![Complex.I, -Complex.I] j *
      (2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4) : ℝ) := by
  have h := (segment_pos ha hb ht).ne'
  fin_cases j
  · show ArctanCurve.curve.du (segment a b t) * velocity (segment a b) t = _
    rw [velocity_segment, ArctanCurve.curve_du]
    show 2 * Complex.I * ((a + t * (b - a) : ℝ) : ℂ) / (1 + ((a + t * (b - a) : ℝ) : ℂ) ^ 4) * _ =
      Complex.I * _
    push_cast
    ring
  · show ArctanCurve.curve.du (sphereInv (segment a b t)) * velocity (sphereInv ∘ segment a b) t = _
    rw [velocity_inv_segment h, sphereInv_segment h, ArctanCurve.curve_du]
    show 2 * Complex.I * (((a + t * (b - a))⁻¹ : ℝ) : ℂ) /
      (1 + (((a + t * (b - a))⁻¹ : ℝ) : ℂ) ^ 4) * _ = -Complex.I * _
    generalize a + t * (b - a) = s at h
    have e : 2 * s⁻¹ / (1 + s⁻¹ ^ 4) * (-(b - a) / s ^ 2) = -(2 * s * (b - a) / (1 + s ^ 4)) := by
      field_simp
      ring
    rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg, ← e]
    push_cast
    ring

/-- The Bergman kernel along both is that of the parameter. -/
theorem bergman_pair (hab : a ≠ b) (j : Fin 2) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : ArctanCurve.curve.bergman (pair a b j s) (pair a b j t) *
      velocity (pair a b j) t * velocity (pair a b j) s = (1 / (s - t) ^ 2 : ℝ) := by
  have h1 := (segment_pos ha hb hs).ne'
  have h2 := (segment_pos ha hb ht).ne'
  have h3 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  fin_cases j
  · show ArctanCurve.curve.bergman (segment a b s) (segment a b t) * velocity (segment a b) t *
      velocity (segment a b) s = _
    rw [velocity_segment, velocity_segment]
    show 1 / (((a + s * (b - a) : ℝ) : ℂ) - ((a + t * (b - a) : ℝ) : ℂ)) ^ 2 * _ * _ = _
    rw [← Complex.ofReal_sub, show a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by ring]
    norm_cast
    field_simp
  · show ArctanCurve.curve.bergman (sphereInv (segment a b s)) (sphereInv (segment a b t)) *
      velocity (sphereInv ∘ segment a b) t * velocity (sphereInv ∘ segment a b) s = _
    rw [velocity_inv_segment h1, velocity_inv_segment h2, sphereInv_segment h1,
      sphereInv_segment h2]
    show 1 / ((((a + s * (b - a))⁻¹ : ℝ) : ℂ) - (((a + t * (b - a))⁻¹ : ℝ) : ℂ)) ^ 2 * _ * _ = _
    rw [← Complex.ofReal_sub, inv_sub_inv h1 h2,
      show a + t * (b - a) - (a + s * (b - a)) = -((s - t) * (b - a)) by ring]
    norm_cast
    rw [div_pow, neg_sq]
    field_simp

/-- The points of both paths. -/
theorem exists_coe_eq_pair {j : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s : ℂ, s ≠ 0 ∧ pair a b j t = s := by
  have h := (segment_pos ha hb ht).ne'
  fin_cases j
  · exact ⟨_, Complex.ofReal_ne_zero.2 h, rfl⟩
  · exact ⟨_, Complex.ofReal_ne_zero.2 (inv_ne_zero h), sphereInv_segment h⟩

variable {I : (n : ℕ) → (Fin n → ℝ → OnePoint ℂ) → ((Fin n → OnePoint ℂ) → ℂ) → ℂ}
  (hI : IsIterated I)
include hI

/-- The integral of `ω^0_3` over three paths, each the given one or its image. -/
theorem integral_form_zero_three_pair (e : Fin 3 → Fin 2) :
    I 3 (pair a b ∘ e) (ArctanCurve.curve.form 0 3) =
      ((∏ i, ![a⁻¹ - b⁻¹, a - b] (e i) - ∏ i, ![b - a, b⁻¹ - a⁻¹] (e i)) / 4 : ℝ) := by
  have h₁ (j : Fin 2) : integralAlong (power (-2)) (pair a b j) = (![a⁻¹ - b⁻¹, a - b] j : ℝ) := by
    rw [integral_power_pair ha hb (by decide)]
    fin_cases j <;> norm_num [div_neg]
  have h₂ (j : Fin 2) : integralAlong (power 0) (pair a b j) = (![b - a, b⁻¹ - a⁻¹] j : ℝ) := by
    rw [integral_power_pair ha hb (by decide)]
    fin_cases j <;> norm_num
  refine (hI.eq_sum (φ := ![power (-2), power 0]) (k := ![1 / 4, -1 / 4]) (fun i j => ?_)
    fun q hq => ?_).trans ?_
  · fin_cases i <;> exact intervalIntegrable_power_pair ha hb _ _
  · rw [form_zero_three fun i => ?_]
    · simp
      ring
    · obtain ⟨t, ht, h⟩ := hq i
      rw [h]
      exact exists_coe_eq_pair ha hb ht
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, h₁,
      h₂]
    push_cast
    ring

/-- The integral of `ω^1_1` is the same for both. -/
theorem integral_form_one_one_pair (j : Fin 2) :
    I 1 (fun _ => pair a b j) (ArctanCurve.curve.form 1 1) =
      ((a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 96 : ℝ) := by
  refine (hI.eq_sum (φ := ![power (-4), power (-2), power 2, power 0])
    (k := ![1 / 32, 1 / 96, -1 / 32, -1 / 96]) (fun i _ => ?_) fun q hq => ?_).trans ?_
  · fin_cases i <;> exact intervalIntegrable_power_pair ha hb _ _
  · obtain ⟨t, ht, h⟩ := hq 0
    rw [show q = fun _ => q 0 from funext fun i => congrArg q (Subsingleton.elim i 0),
      form_one_one (h ▸ exists_coe_eq_pair ha hb ht)]
    simp [Fin.sum_univ_four]
    ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, integral_power_pair ha hb (show (-4 : ℤ) ≠ -1 by decide),
      integral_power_pair ha hb (show (-2 : ℤ) ≠ -1 by decide),
      integral_power_pair ha hb (show (2 : ℤ) ≠ -1 by decide),
      integral_power_pair ha hb (show (0 : ℤ) ≠ -1 by decide)]
    fin_cases j <;> norm_num <;> ring

end FurtherNotions.ArctanSegment

end

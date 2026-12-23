/-
Reparametrising a knot so that two given parameters become the two crossing parameters.
-/
import Canon.Lemmas.Knot.Reparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Moving two parameters of a knot to `π / 2` and `3π / 2`

The sum principle works with knots that cross a surface exactly at the parameters with
`cos t = 0`.  A knot that crosses at two other parameters `t₁ < t₂ < t₁ + 2π` is brought to this
form by a change of parameter.

## Main results

* `Knot.exists_reparam_crossings`: a lift `φ` of an orientation-preserving diffeomorphism of the
  circle with `φ (π / 2) = t₁` and `φ (3π / 2) = t₂`.
* `Knot.Link.exists_reparam_crossings`: the knot `K ∘ φ`, isotopic to `K`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **Moving two parameters of the circle.**  For `t₁ < t₂ < t₁ + 2π` there is a lift `φ` of an
orientation-preserving diffeomorphism of the circle (a smooth map of the line with positive
derivative that commutes with the translation by `2π`) with `φ (π / 2) = t₁` and
`φ (3π / 2) = t₂`.  It is a translate of the lift `t ↦ t + 2 arctan (r sin t / (1 - r cos t))` of
the Möbius transformation `z ↦ (z - r) / (1 - r z)` of the unit circle, `-1 < r < 1`. -/
theorem exists_reparam_crossings {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₂ < t₁ + 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ φ (Real.pi / 2) = t₁ ∧
      φ (3 * Real.pi / 2) = t₂ := by
  have hπ := Real.pi_pos
  set θ : ℝ := (Real.pi - (t₂ - t₁)) / 4 with hθ
  have hθ1 : -(Real.pi / 4) < θ := by rw [hθ]; linarith
  have hθ2 : θ < Real.pi / 4 := by rw [hθ]; linarith
  set r : ℝ := Real.tan θ with hr
  have hr1 : r < 1 := by
    rw [hr, ← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hθ2
  have hr2 : -1 < r := by
    rw [hr, ← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hθ1
  have hatan : Real.arctan r = θ := Real.arctan_tan (by linarith) (by linarith)
  have hD : ∀ t : ℝ, 0 < 1 - r * Real.cos t := by
    intro t
    have h : |r * Real.cos t| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (abs_lt.mpr ⟨hr2, hr1⟩)
        (Real.abs_cos_le_one t)
    linarith [le_abs_self (r * Real.cos t)]
  set u : ℝ → ℝ := fun t => r * Real.sin t / (1 - r * Real.cos t) with hu
  set φ : ℝ → ℝ := fun t => t + (t₁ - Real.pi / 2 - 2 * θ) + 2 * Real.arctan (u t) with hφ
  have hus : ContDiff ℝ ∞ u :=
    (contDiff_const.mul Real.contDiff_sin).div (contDiff_const.sub (contDiff_const.mul
      Real.contDiff_cos)) fun t => (hD t).ne'
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.add contDiff_const).add
      (contDiff_const.mul (Real.contDiff_arctan.comp hus))
  · intro t
    have hu' : HasDerivAt u ((r * Real.cos t * (1 - r * Real.cos t) -
        r * Real.sin t * (r * Real.sin t)) / (1 - r * Real.cos t) ^ 2) t := by
      have h1 : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul r
      have h2 : HasDerivAt (fun t => 1 - r * Real.cos t) (r * Real.sin t) t := by
        have := ((Real.hasDerivAt_cos t).const_mul r).const_sub 1
        simpa using this
      exact h1.div h2 (hD t).ne'
    have hφ' : HasDerivAt φ (1 + 2 * (1 / (1 + u t ^ 2) * ((r * Real.cos t *
        (1 - r * Real.cos t) - r * Real.sin t * (r * Real.sin t)) /
        (1 - r * Real.cos t) ^ 2))) t :=
      ((hasDerivAt_id t).add_const _).add (hu'.arctan.const_mul 2)
    rw [hφ'.deriv]
    have hsc := Real.sin_sq_add_cos_sq t
    have hpos : 0 < (1 - r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := by
      have := hD t
      positivity
    have key : 1 + 2 * (1 / (1 + u t ^ 2) * ((r * Real.cos t * (1 - r * Real.cos t) -
        r * Real.sin t * (r * Real.sin t)) / (1 - r * Real.cos t) ^ 2)) =
        (1 - r ^ 2) / ((1 - r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) := by
      have hDne := (hD t).ne'
      have h3 : 1 + u t ^ 2 = ((1 - r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) /
          (1 - r * Real.cos t) ^ 2 := by
        simp only [hu]
        field_simp
      rw [h3]
      field_simp
      nlinarith [hsc]
    rw [key]
    exact div_pos (by nlinarith) hpos
  · intro t
    simp only [hφ, hu, Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring
  · simp only [hφ, hu, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero,
      div_one, hatan]
    ring
  · have hs : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hc : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [hφ, hu, hs, hc, mul_neg, mul_one, mul_zero, sub_zero, div_one, Real.arctan_neg,
      hatan]
    rw [hθ]
    ring

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Reparametrising a knot at two parameters.**  For a knot `K` and parameters
`t₁ < t₂ < t₁ + 2π` there are a lift `φ` of an orientation-preserving diffeomorphism of the
circle with `φ (π / 2) = t₁`, `φ (3π / 2) = t₂` and a knot `K'` isotopic to `K` with
`K' t = K (φ t)`: the points `K t₁`, `K t₂` are the points of `K'` at the parameters `π / 2` and
`3π / 2`. -/
theorem exists_reparam_crossings (K : Link I M 1) {t₁ t₂ : ℝ} (h₁ : t₁ < t₂)
    (h₂ : t₂ < t₁ + 2 * Real.pi) :
    ∃ (φ : ℝ → ℝ) (K' : Link I M 1), ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ φ (Real.pi / 2) = t₁ ∧
      φ (3 * Real.pi / 2) = t₂ ∧ (∀ t, K' 0 t = K 0 (φ t)) ∧ K.IsotopicB K' := by
  obtain ⟨φ, hφ, hpos, hper, hφ₁, hφ₂⟩ := Knot.exists_reparam_crossings h₁ h₂
  exact ⟨φ, K.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hpos) (fun _ => hper), hφ, hpos, hper,
    hφ₁, hφ₂, fun _ => rfl, K.isotopic_reparam _ _ _ _⟩

end Link

end Knot

/-
The calculus of the Schwarzian derivative.
-/
import Canon.Lemmas.TopologicalRecursion.Schwarzian

/-!
# The Schwarzian derivative

The Schwarzian derivative obeys the cocycle rule, vanishes on linear fractional maps, so is not
changed by composing one on the left, and the quotient of two solutions of `η'' + (p / 2) η = 0`
with non-zero Wronskian has Schwarzian derivative `p`.  We use
`TopologicalRecursion.schwarzianOf`, which takes the first derivative as its argument.

## Main results

* `Kleinian.Schwarzian.schwarzianOf_comp`: the cocycle rule.
* `Kleinian.Schwarzian.schwarzianOf_moebius_comp`: composition with a linear fractional map.
* `Kleinian.Schwarzian.schwarzianOf_div`: quotients of solutions of the linear equation.
-/

open Filter TopologicalRecursion
open scoped Topology

noncomputable section

namespace Kleinian.Schwarzian

variable {f g η₁ η₂ p : ℂ → ℂ} {z : ℂ}

/-- **The cocycle rule** `S(f ∘ g) = (S f ∘ g) g'² + S g`. -/
theorem schwarzianOf_comp (hf : AnalyticAt ℂ f (g z)) (hg : AnalyticAt ℂ g z)
    (hf' : deriv f (g z) ≠ 0) (hg' : deriv g z ≠ 0) :
    schwarzianOf (deriv fun w => f (g w)) z =
      schwarzianOf (deriv f) (g z) * deriv g z ^ 2 + schwarzianOf (deriv g) z := by
  obtain ⟨h1, h2, h3⟩ := deriv_three_of_eventuallyEq hf hg
    (EventuallyEq.refl _ fun w => f (g w))
  simp only [schwarzianOf]
  rw [← h3, ← h2, ← h1]
  field_simp
  ring

/-- Functions that agree near a point have the same Schwarzian derivative there. -/
theorem schwarzianOf_congr (h : f =ᶠ[𝓝 z] g) :
    schwarzianOf (deriv f) z = schwarzianOf (deriv g) z := by
  simp only [schwarzianOf]
  rw [h.deriv.eq_of_nhds, h.deriv.deriv.eq_of_nhds, h.deriv.deriv.deriv.eq_of_nhds]

/-- The derivative of a linear fractional map. -/
theorem hasDerivAt_linearFractional {a b c d w : ℂ} (hw : c * w + d ≠ 0) :
    HasDerivAt (fun w => (a * w + b) / (c * w + d)) ((a * d - b * c) / (c * w + d) ^ 2) w :=
  ((((hasDerivAt_id w).const_mul a).add_const b).div
    (((hasDerivAt_id w).const_mul c).add_const d) hw).congr_deriv (by simp; ring)

/-- A linear fractional map has Schwarzian derivative zero. -/
theorem schwarzianOf_linearFractional {a b c d w : ℂ} (hdet : a * d - b * c ≠ 0)
    (hw : c * w + d ≠ 0) :
    schwarzianOf (deriv fun w => (a * w + b) / (c * w + d)) w = 0 := by
  have hev : ∀ᶠ u in 𝓝 w, c * u + d ≠ 0 :=
    (((continuous_const.mul continuous_id).add continuous_const).continuousAt).eventually_ne hw
  have e1 : deriv (fun w => (a * w + b) / (c * w + d)) =ᶠ[𝓝 w]
      fun u => (a * d - b * c) / (c * u + d) ^ 2 := by
    filter_upwards [hev] with u hu using (hasDerivAt_linearFractional hu).deriv
  have d1 : ∀ u, c * u + d ≠ 0 → HasDerivAt (fun u => (a * d - b * c) / (c * u + d) ^ 2)
      (-2 * c * (a * d - b * c) / (c * u + d) ^ 3) u := fun u hu =>
    ((hasDerivAt_const u (a * d - b * c)).div
      (((hasDerivAt_id u).const_mul c).add_const d |>.fun_pow 2) (pow_ne_zero 2 hu)).congr_deriv
      (by simp; field_simp)
  have e2 : deriv (deriv fun w => (a * w + b) / (c * w + d)) =ᶠ[𝓝 w]
      fun u => -2 * c * (a * d - b * c) / (c * u + d) ^ 3 := by
    filter_upwards [e1.eventually_nhds, hev] with u hu hu' using
      (EventuallyEq.deriv_eq hu).trans (d1 u hu').deriv
  have d2 : HasDerivAt (fun u => -2 * c * (a * d - b * c) / (c * u + d) ^ 3)
      (6 * c ^ 2 * (a * d - b * c) / (c * w + d) ^ 4) w :=
    ((hasDerivAt_const w (-2 * c * (a * d - b * c))).div
      (((hasDerivAt_id w).const_mul c).add_const d |>.fun_pow 3) (pow_ne_zero 3 hw)).congr_deriv
      (by simp; field_simp; ring)
  rw [schwarzianOf, e2.deriv_eq, d2.deriv, e2.eq_of_nhds, e1.eq_of_nhds]
  field_simp
  ring

/-- Composing a linear fractional map on the left does not change the Schwarzian derivative. -/
theorem schwarzianOf_moebius_comp {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hf : AnalyticAt ℂ f z) (hf' : deriv f z ≠ 0) (hw : c * f z + d ≠ 0) :
    schwarzianOf (deriv fun w => (a * f w + b) / (c * f w + d)) z = schwarzianOf (deriv f) z := by
  have h := schwarzianOf_comp (f := fun w => (a * w + b) / (c * w + d)) (g := f) (z := z)
    (((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hw) hf
    (by rw [(hasDerivAt_linearFractional hw).deriv]; exact div_ne_zero hdet (pow_ne_zero 2 hw)) hf'
  rw [h, schwarzianOf_linearFractional hdet hw, zero_mul, zero_add]

/-- The Wronskian of two functions. -/
def wronskian (η₁ η₂ : ℂ → ℂ) (z : ℂ) : ℂ :=
  η₂ z * deriv η₁ z - η₁ z * deriv η₂ z

/-- The Wronskian of two solutions has derivative zero. -/
theorem hasDerivAt_wronskian (h₁ : AnalyticAt ℂ η₁ z) (h₂ : AnalyticAt ℂ η₂ z)
    (e₁ : deriv (deriv η₁) z = -(p z / 2) * η₁ z) (e₂ : deriv (deriv η₂) z = -(p z / 2) * η₂ z) :
    HasDerivAt (wronskian η₁ η₂) 0 z :=
  ((h₂.differentiableAt.hasDerivAt.fun_mul h₁.deriv.differentiableAt.hasDerivAt).fun_sub
    (h₁.differentiableAt.hasDerivAt.fun_mul h₂.deriv.differentiableAt.hasDerivAt)).congr_deriv
    (by rw [e₁, e₂]; ring)

/-- The quotient of two solutions of `η'' + (p / 2) η = 0` has Schwarzian derivative `p` where the
denominator and the Wronskian do not vanish. -/
theorem schwarzianOf_div (h₁ : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ η₁ w ∧ AnalyticAt ℂ η₂ w)
    (he : ∀ᶠ w in 𝓝 z, deriv (deriv η₁) w = -(p w / 2) * η₁ w ∧
      deriv (deriv η₂) w = -(p w / 2) * η₂ w)
    (h0 : η₂ z ≠ 0) (hW : wronskian η₁ η₂ z ≠ 0) :
    schwarzianOf (deriv fun w => η₁ w / η₂ w) z = p z := by
  have hev := h₁.self_of_nhds.2.continuousAt.eventually_ne h0
  have e1 : deriv (fun w => η₁ w / η₂ w) =ᶠ[𝓝 z] fun w => wronskian η₁ η₂ w / η₂ w ^ 2 := by
    filter_upwards [h₁, hev] with w hw hw0
    refine ((hw.1.differentiableAt.hasDerivAt.div hw.2.differentiableAt.hasDerivAt hw0).congr_deriv
      ?_).deriv
    rw [wronskian]
    ring
  have d1 : ∀ᶠ w in 𝓝 z, HasDerivAt (fun w => wronskian η₁ η₂ w / η₂ w ^ 2)
      (-2 * wronskian η₁ η₂ w * deriv η₂ w / η₂ w ^ 3) w := by
    filter_upwards [h₁, he, hev] with w hw hwe hw0
    refine ((hasDerivAt_wronskian hw.1 hw.2 hwe.1 hwe.2).div
      (hw.2.differentiableAt.hasDerivAt.fun_pow 2) (pow_ne_zero 2 hw0)).congr_deriv ?_
    simp
    field_simp
  have e2 : deriv (deriv fun w => η₁ w / η₂ w) =ᶠ[𝓝 z]
      fun w => -2 * wronskian η₁ η₂ w * deriv η₂ w / η₂ w ^ 3 := by
    filter_upwards [e1.eventually_nhds, d1] with w hw hw' using
      (EventuallyEq.deriv_eq hw).trans hw'.deriv
  obtain ⟨ha₁, ha₂⟩ := h₁.self_of_nhds
  obtain ⟨he₁, he₂⟩ := he.self_of_nhds
  have d2 : HasDerivAt (fun w => -2 * wronskian η₁ η₂ w * deriv η₂ w / η₂ w ^ 3)
      (wronskian η₁ η₂ z * (p z * η₂ z ^ 2 + 6 * deriv η₂ z ^ 2) / η₂ z ^ 4) z := by
    refine ((((hasDerivAt_wronskian ha₁ ha₂ he₁ he₂).const_mul (-2)).fun_mul
      ha₂.deriv.differentiableAt.hasDerivAt).div (ha₂.differentiableAt.hasDerivAt.fun_pow 3)
      (pow_ne_zero 3 h0)).congr_deriv ?_
    rw [he₂]
    simp
    field_simp
    ring
  rw [schwarzianOf, e2.deriv_eq, d2.deriv, e2.eq_of_nhds, e1.eq_of_nhds]
  field_simp
  ring

end Kleinian.Schwarzian

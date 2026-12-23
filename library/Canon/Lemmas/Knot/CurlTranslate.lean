/-
The curl and its translates along the directions fixed by the exchange of the first and the third
coordinate have Gauss linking integral zero.
-/
import Canon.Lemmas.Analysis.GaussLinking.DiagonalReflection
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.Knot.GaussLinking

/-!
# The curl and its translates

The reflection of `ℝ³` in the plane `x = z` carries the curl curve `t ↦ (cos t, sin 2t, sin t)` to
itself, run backwards from another starting point.  A reflection changes the sign of the Gauss
linking integral, while reversing both curves and moving their starting points does not.  Hence
the curl and its translate by a vector that the reflection fixes have Gauss linking integral `0`.

The plane diagram of the curl has writhe `1`, so this tells the constant field along the third
coordinate axis, whose push-off has linking integral `4π` with the curl, from the constant fields
in the plane `x = z`, such as the one along the second coordinate axis.

## Main results

* `Knot.linkingIntegral_diagonalReflection`: reflecting two curves in the plane `x = z` changes
  the sign of their Gauss linking integral.
* `Knot.linkingIntegral_comp_add`: shifting the parameters of two closed curves does not change
  it.
* `Knot.linkingIntegral_curlCurve_add_eq_zero`: the curl and its translate by a vector with equal
  first and third coordinates have Gauss linking integral `0`.
-/

noncomputable section

namespace Knot

/-- Reflecting both curves in the plane `x = z` changes the sign of the Gauss linking integral. -/
theorem linkingIntegral_diagonalReflection (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    linkingIntegral (fun s => !₂[c₁ s 2, c₁ s 1, c₁ s 0])
      (fun t => !₂[c₂ t 2, c₂ t 1, c₂ t 0]) = -linkingIntegral c₁ c₂ := by
  have h : ∀ x : EuclideanSpace ℝ (Fin 3),
      coords3 !₂[x 2, x 1, x 0] = GaussLinking.diagonalReflection (coords3 x) := by
    intro x
    simp [coords3_apply, GaussLinking.diagonalReflection_apply]
  unfold linkingIntegral
  simp only [h]
  exact GaussLinking.gaussLinking_diagonalReflection _ _ _

/-- Shifting the parameters of two closed curves of period `2π` does not change their Gauss
linking integral. -/
theorem linkingIntegral_comp_add {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp₁ : Function.Periodic c₁ (2 * Real.pi)) (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (a b : ℝ) :
    linkingIntegral (fun s => c₁ (s + a)) (fun t => c₂ (t + b)) = linkingIntegral c₁ c₂ :=
  GaussLinking.gaussLinking_comp_add (c₁ := fun s => coords3 (c₁ s))
    (c₂ := fun t => coords3 (c₂ t)) (fun s => congrArg coords3 (hp₁ s))
    (fun t => congrArg coords3 (hp₂ t)) a b

/-- The reflection in the plane `x = z` carries the point of parameter `t` of the curl curve to
the point of parameter `π / 2 - t`. -/
theorem curlCurve_pi_div_two_sub (t : ℝ) :
    curlCurve (Real.pi / 2 - t) = !₂[curlCurve t 2, curlCurve t 1, curlCurve t 0] := by
  have h2 : 2 * (Real.pi / 2 - t) = Real.pi - 2 * t := by ring
  ext i
  fin_cases i
  · simp [curlCurve, Real.cos_pi_div_two_sub]
  · simp [curlCurve, h2, Real.sin_pi_sub]
  · simp [curlCurve, Real.sin_pi_div_two_sub]

/-- **The curl and its translate along a direction of the plane `x = z` are not linked.**  For a
vector `v` whose first and third coordinates agree, the curl curve and its translate by `v` have
Gauss linking integral `0`. -/
theorem linkingIntegral_curlCurve_add_eq_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 = v 2) :
    linkingIntegral curlCurve (fun t => curlCurve t + v) = 0 := by
  set c₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => curlCurve t + v with hc₂
  have hp₂ : Function.Periodic c₂ (2 * Real.pi) := fun t => by
    simp only [hc₂, periodic_curlCurve t]
  -- the two curves, shifted by a quarter turn
  set d₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => curlCurve (s + Real.pi / 2) with hd₁
  set d₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => c₂ (t + Real.pi / 2) with hd₂
  have hq₁ : Function.Periodic d₁ (2 * Real.pi) := fun s => by
    simp only [hd₁]
    rw [add_right_comm]
    exact periodic_curlCurve _
  have hq₂ : Function.Periodic d₂ (2 * Real.pi) := fun t => by
    simp only [hd₂]
    rw [add_right_comm]
    exact hp₂ _
  -- the reflected curves are the shifted curves run backwards
  have e₁ : (fun s => (!₂[curlCurve s 2, curlCurve s 1, curlCurve s 0] :
      EuclideanSpace ℝ (Fin 3))) = fun s => d₁ (-s) := by
    funext s
    rw [← curlCurve_pi_div_two_sub]
    simp only [hd₁]
    congr 1
    ring
  have e₂ : (fun t => (!₂[c₂ t 2, c₂ t 1, c₂ t 0] : EuclideanSpace ℝ (Fin 3))) =
      fun t => d₂ (-t) := by
    funext t
    have h3 : d₂ (-t) = curlCurve (Real.pi / 2 - t) + v := by
      simp only [hd₂, hc₂]
      congr 2
      ring
    rw [h3, curlCurve_pi_div_two_sub]
    ext i
    fin_cases i
    · simp [hc₂, hv]
    · simp [hc₂]
    · simp [hc₂, hv]
  have key := linkingIntegral_diagonalReflection curlCurve c₂
  rw [e₁, e₂, linkingIntegral_comp_neg_left _ hq₁, linkingIntegral_comp_neg_right _ hq₂, neg_neg,
    linkingIntegral_comp_add periodic_curlCurve hp₂] at key
  linarith

end Knot

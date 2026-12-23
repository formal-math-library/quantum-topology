/-
The framed Heegaard diagram of genus one of the 3-sphere for a twisted framing.
-/
import Canon.Lemmas.Kuperberg.FramedClifford
import Canon.Lemmas.Kuperberg.FrameTwist

/-!
# The genus-one diagram of the 3-sphere with a twisted framing

The turned quaternion frame `Kuperberg.cliffordFrame` is twisted about its first vector by the
function `r = (x₀ - x₂) / √2`, which is `1` at the base point of the lower circle, `-1` at the
base point of the upper circle and `0` at the crossing of the standard Heegaard diagram of genus
one. The diagram is framed by the twisted framing as well; the integers of the circles and the
first integer of the crossing are the same, and the second integer of the crossing is `-2`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-- The function `(x₀ - x₂) / √2` on the 3-sphere is continuous. -/
theorem continuous_cliffordTwist : Continuous cliffordTwist := by
  have h : ∀ i : Fin 4, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (p : EuclideanSpace ℝ (Fin 4)) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  exact ((h 0).sub (h 2)).div_const _

section Circles

variable {c : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The twisting function along the lower circle. -/
theorem cliffordTwist_cliffordLower
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) (u : Circle) :
    cliffordTwist (c u) = ((u : ℂ).re + 1) / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  rw [cliffordTwist, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  rw [h2]
  ring

/-- The twisting function along the upper circle. -/
theorem cliffordTwist_cliffordUpper
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) (u : Circle) :
    cliffordTwist (c u) = -(1 + (u : ℂ).re) / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  rw [cliffordTwist, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  rw [h2]
  ring

/-- The centre of the chart at the base point of the lower circle. -/
theorem turnedCliffordChart_zero_eq_cliffordLower
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) :
    turnedCliffordChart (cA := 1) (sA := 0) (cB := -1) (sB := 0) (by norm_num) (by norm_num)
      (1 / 2) 0 = c 1 := by
  apply Subtype.ext
  rw [coe_turnedCliffordChart_zero, hc, Circle.coe_one, Complex.one_re, Complex.one_im,
    zero_div]

/-- The centre of the chart at the base point of the upper circle. -/
theorem turnedCliffordChart_zero_eq_cliffordUpper
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    turnedCliffordChart (cA := -1) (sA := 0) (cB := 1) (sB := 0) (by norm_num) (by norm_num)
      (1 / 2) 0 = c 1 := by
  apply Subtype.ext
  rw [coe_turnedCliffordChart_zero, hc, Circle.coe_one, Complex.one_re, Complex.one_im,
    zero_div]

end Circles

variable {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The standard Heegaard diagram of genus one of the 3-sphere is framed by the turned
quaternion frame twisted by `(x₀ - x₂) / √2` full turns about its first vector: both circles
have the total rotation `1 / 2`, and the crossing has `n = -1` and `t = -2`. -/
theorem isFramedHeegaardCode_clifford_twist
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {X : Type*} [Unique X] :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) (twistFrame cliffordFrame cliffordTwist)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => (1 / 2, [(default : X)])) (fun _ => (1 / 2, [(default : X)])) (fun _ => -1)
      (fun _ => -2) := by
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2,
      (Circle.exp π : ℂ).re / √2, (Circle.exp π : ℂ).im / √2] := fun i u => by
    rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[(Circle.exp π : ℂ).re / √2,
      (Circle.exp π : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  obtain ⟨t', h, ht⟩ := (isFramedHeegaardCode_clifford hα hβ (X := X)).twist
    continuous_cliffordTwist (a := fun _ => 1) (b := fun _ => -1)
    (fun i => by rw [cliffordTwist_cliffordLower (hα i)]; simp)
    (fun j => by rw [cliffordTwist_cliffordUpper (hβ j)]; simp)
    (fun i j z w hzw => ⟨0, by
      have hz := ((Manifold3.clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π)
        (hα' i) (hβ' j) z w).1 hzw).1
      rw [cliffordTwist_cliffordLower (hα i), hz, Manifold3.circle_exp_pi_re]
      simp⟩)
  have e : t' = fun _ => -2 := funext fun x => by
    have h1 := ht x 0 0 (by simp [Subsingleton.elim x default])
      (by simp [Subsingleton.elim x default])
    simpa using h1
  rwa [e] at h

/-- Rotation and twist of the twisted framing along the two circles, with their values at the
crossing: the rotations are `1 / 8` and `3 / 8`; the twist of the lower circle goes from
`-9 / 8` at the base point to `-1 / 2`, that of the upper circle from `11 / 8` to `1 / 2`. -/
theorem exists_clifford_twist_rotations
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    ∃ ϑl ψl ϑu ψu : ℝ → ℝ,
      (IsCircleRotation (I := 𝓡 3) (twistFrame cliffordFrame cliffordTwist) cliffordHeight (α 0)
          (-1) ϑl ψl (1 / 2) (-9 / 8) ∧
        ∃ χ, IsBaseChart (Manifold.sphereOrientation 3) (twistFrame cliffordFrame cliffordTwist)
          cliffordHeight χ ∧ χ 0 = α 0 1) ∧
      (IsCircleRotation (I := 𝓡 3) (twistFrame cliffordFrame cliffordTwist) cliffordHeight (β 0)
          1 ϑu ψu (1 / 2) (11 / 8) ∧
        ∃ χ, IsBaseChart (Manifold.sphereOrientation 3) (twistFrame cliffordFrame cliffordTwist)
          cliffordHeight χ ∧ χ 0 = β 0 1) ∧
      ϑl π = 1 / 8 ∧ ϑu π = 3 / 8 ∧ ψl π = -1 / 2 ∧ ψu π = 1 / 2 := by
  obtain ⟨ϑl, ψl, hϑl, hψl, hangl, hl0, hlπ, hl2, hψl0, hψlπ, hψl2⟩ := exists_cliffordLowerAngles
  obtain ⟨ϑu, ψu, hϑu, hψu, hangu, hu0, huπ, hu2, hψu0, hψuπ, hψu2⟩ := exists_cliffordUpperAngles
  have el : cliffordTwist (α 0 1) = 1 := by
    rw [cliffordTwist_cliffordLower (hα 0)]
    simp
  have eu : cliffordTwist (β 0 1) = -1 := by
    rw [cliffordTwist_cliffordUpper (hβ 0)]
    simp
  have elπ : cliffordTwist (α 0 (Circle.exp π)) = 0 := by
    rw [cliffordTwist_cliffordLower (hα 0), Manifold3.circle_exp_pi_re]
    simp
  have euπ : cliffordTwist (β 0 (Circle.exp π)) = 0 := by
    rw [cliffordTwist_cliffordUpper (hβ 0), Manifold3.circle_exp_pi_re]
    simp
  have hl := (isCircleRotation_cliffordLower (hα 0) hϑl hψl hangl hl0 hl2 hψl0 hψl2).twist
    continuous_cliffordTwist (fun z hz => by
      rw [el] at hz
      have h8 : (8 * z : ℤ) = -9 := by
        have h9 : (8 : ℝ) * z = -9 := by linarith
        exact_mod_cast h9
      omega)
  have hu := (isCircleRotation_cliffordUpper (hβ 0) hϑu hψu hangu hu0 hu2 hψu0 hψu2).twist
    continuous_cliffordTwist (fun z hz => by
      rw [eu] at hz
      have h8 : (8 * z : ℤ) = 11 := by
        have h9 : (8 : ℝ) * z = 11 := by linarith
        exact_mod_cast h9
      omega)
  rw [el, show (-1 / 8 : ℝ) - 1 = -9 / 8 by norm_num] at hl
  rw [eu, show (3 / 8 : ℝ) - -1 = 11 / 8 by norm_num] at hu
  refine ⟨ϑl, _, ϑu, _, ⟨hl, _, isBaseChart_clifford_lower.twist cliffordTwist,
    turnedCliffordChart_zero_eq_cliffordLower (hα 0)⟩,
    ⟨hu, _, isBaseChart_clifford_upper.twist cliffordTwist,
      turnedCliffordChart_zero_eq_cliffordUpper (hβ 0)⟩, hlπ, huπ, ?_, ?_⟩
  · rw [elπ, hψlπ, sub_zero]
  · rw [euπ, hψuπ, sub_zero]

end Kuperberg

/-
A vector field which is compared with the direction of the fan lines: algebra.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Comparison of a combing with the lines of a fan: algebra

Let `(p, y, w)` be a unit vector with `w ≥ 0`, let `R > 0`, and let the vector field with the
radial coefficient `φ` and the horizontal coefficient `G` have at `R (p, y, w)` the coordinates
`(φ p - w, φ y + G, φ w + p)`. The lines of the fan which leaves the point `(q, h, 0)` of the
unit circle have there the direction `(2 R w (q - R p), 2 R w (h - R y), D - 2 R² w²)`, with `D`
the squared distance from this point. These lemmas say when the first is not a positive multiple
of the second: near the origin by the sign of one of the first two coordinates, near infinity
by the sign of the first coordinate after the reflection in the unit sphere, and in between
because there the field is the image of `p ↦ p i` under a stereographic projection.

## Main results

* `Kuperberg.SphereCircle.fan_pos`: for `w > 0` a positive multiple has `p > 0`.
* `Kuperberg.SphereCircle.fan_left`, `Kuperberg.SphereCircle.fan_right`: the two sign tests.
* `Kuperberg.SphereCircle.fan_radial_left`, `fan_radial_right`: the same with the radial vector.
* `Kuperberg.SphereCircle.fan_model`: the middle band.
-/

namespace Kuperberg.SphereCircle

/-- In a chart around the centre of a fan, the field of the left-invariant combing, written at
the offset `(X, s, Z)` from the centre with `Z > 0`, is no positive multiple of the direction of
the fan lines. -/
theorem fan_model_chart {X s Z n μ : ℝ} (hn : n = X ^ 2 + s ^ 2 + Z ^ 2) (hZ : 0 < Z) (hμ : 0 < μ)
    (e₁ : s + n - 2 * X ^ 2 = μ * (-2 * Z * X))
    (e₂ : -Z - X - 2 * X * s = μ * (-2 * Z * s))
    (e₃ : 1 / 2 + s - 2 * X * Z = μ * (n - 2 * Z ^ 2)) : False := by
  have hn0 : 0 < n := by
    rw [hn]
    positivity
  have hμn : μ * Z * n = X * n - Z / 2 := by
    subst hn
    linear_combination X * e₁ + s * e₂ + Z * e₃
  have h1 : (s + n) * n = X * Z := by
    linear_combination n * e₁ + (-2 * X) * hμn
  have h2 : -(X * n) = Z * (n + s) := by
    linear_combination n * e₂ + (-2 * s) * hμn
  have h3 : (s + n) * (n ^ 2 + Z ^ 2) = 0 := by
    linear_combination n * h1 + (-Z) * h2
  have h4 : s + n = 0 :=
    (mul_eq_zero.1 h3).resolve_right (ne_of_gt (by positivity))
  have h5 : X = 0 := by
    have h6 : X * n = 0 := by linear_combination -h2 + (-Z) * h4
    exact (mul_eq_zero.1 h6).resolve_right hn0.ne'
  rw [h5] at hμn
  nlinarith [mul_pos (mul_pos hμ hZ) hn0]

variable {h q p y w R φ G D lam : ℝ}

/-- A field of the form `(φ p - w, φ y + G, φ w + p)` can be a positive multiple of the
direction of the fan lines off the surface only where `p > 0`. -/
theorem fan_pos (hq : 0 < q) (hR : 0 < R) (hw : 0 < w) (hlam : 0 < lam) (hD : 0 ≤ D)
    (E₁ : φ * p - w = lam * (2 * R * w * (q - R * p)))
    (E₃ : φ * w + p = lam * (D - 2 * R ^ 2 * w ^ 2)) : 0 < p := by
  have h0 : p ^ 2 + w ^ 2 = lam * (D * p - 2 * R * q * w ^ 2) := by
    linear_combination p * E₃ - w * E₁
  have h1 : 0 < D * p - 2 * R * q * w ^ 2 := by
    have : 0 < p ^ 2 + w ^ 2 := by positivity
    rw [h0] at this
    exact (pos_iff_pos_of_mul_pos this).1 hlam
  by_contra hp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hD (not_lt.1 hp),
    mul_pos (mul_pos hR hq) (pow_pos hw 2)]

/-- Near the origin, a field is no positive multiple of the direction of the fan lines if
`φ p ≤ w` or `G + φ y ≤ 0`. -/
theorem fan_left (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (hR : 0 < R) (hRq : R < q) (hqh : q ≤ h)
    (hw : 0 < w) (hlam : 0 < lam)
    (E₁ : φ * p - w = lam * (2 * R * w * (q - R * p)))
    (E₂ : φ * y + G = lam * (2 * R * w * (h - R * y)))
    (hc : φ * p ≤ w ∨ G + φ * y ≤ 0) : False := by
  have hp : p ≤ 1 := by nlinarith
  have hy : y ≤ 1 := by nlinarith
  have h1 : 0 < q - R * p := by nlinarith
  have h2 : 0 < h - R * y := by nlinarith
  have h3 : 0 < lam * (2 * R * w * (q - R * p)) := by positivity
  have h4 : 0 < lam * (2 * R * w * (h - R * y)) := by positivity
  rcases hc with hc | hc <;> linarith

/-- Near infinity, a field is no positive multiple of the direction of the fan lines if
`(φ + 2 G y) p + w ≥ 0`: the sign test for the field reflected in the unit sphere. -/
theorem fan_right (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (hRq : 1 < R * q) (hw : 0 < w) (hlam : 0 < lam)
    (hD : D = R ^ 2 + 1 - 2 * R * (q * p + h * y))
    (E₁ : φ * p - w = lam * (2 * R * w * (q - R * p)))
    (E₂ : φ * y + G = lam * (2 * R * w * (h - R * y)))
    (E₃ : φ * w + p = lam * (D - 2 * R ^ 2 * w ^ 2))
    (hc : 0 ≤ (φ + 2 * G * y) * p + w) : False := by
  have h0 : -(φ + 2 * G * y) * p - w = lam * (2 * w * (R * q - p)) := by
    subst hD
    linear_combination (1 - 2 * p ^ 2) * E₁ + (-2 * p * y) * E₂ + (-2 * p * w) * E₃ +
      (2 * φ * p + 2 * lam * w * (R ^ 2 * p) * 2) * hs
  have hp : p ≤ 1 := by nlinarith
  have h1 : 0 < R * q - p := by linarith
  have h2 : 0 < lam * (2 * w * (R * q - p)) := by positivity
  nlinarith

/-- Near the origin, a field with `φ p ≤ w` is no sum of non-negative multiples of the direction of
the fan lines and of the radial vector with a positive multiple among them. -/
theorem fan_radial_left {c : ℝ} (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (hR : 0 < R) (hRq : R < q)
    (hw : 0 < w) (hp : 0 < p) (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (E₁ : φ * p - w = lam * (2 * R * w * (q - R * p)) + c * p) (h : φ * p ≤ w) :
    lam = 0 ∧ c = 0 := by
  have hp1 : p ≤ 1 := by nlinarith
  have h1 : 0 < q - R * p := by nlinarith
  have h2 : 0 < 2 * R * w * (q - R * p) := by positivity
  have h3 := mul_nonneg hlam h2.le
  have h4 := mul_nonneg hc hp.le
  exact ⟨(mul_eq_zero.1 (by linarith : lam * (2 * R * w * (q - R * p)) = 0)).resolve_right h2.ne',
    (mul_eq_zero.1 (by linarith : c * p = 0)).resolve_right hp.ne'⟩

/-- Near infinity, a field with `(φ + 2 G y) p + w ≥ 0` is no sum of non-negative multiples of the
direction of the fan lines and of the radial vector reversed with a positive multiple among them. -/
theorem fan_radial_right {c : ℝ} (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (hRq : 1 < R * q) (hw : 0 < w)
    (hp : 0 < p) (hlam : 0 ≤ lam) (hc : c ≤ 0) (hD : D = R ^ 2 + 1 - 2 * R * (q * p + h * y))
    (E₁ : φ * p - w = lam * (2 * R * w * (q - R * p)) + c * p)
    (E₂ : φ * y + G = lam * (2 * R * w * (h - R * y)) + c * y)
    (E₃ : φ * w + p = lam * (D - 2 * R ^ 2 * w ^ 2) + c * w)
    (hc' : 0 ≤ (φ + 2 * G * y) * p + w) : lam = 0 ∧ c = 0 := by
  have h0 : -(φ + 2 * G * y) * p - w = lam * (2 * w * (R * q - p)) - c * p := by
    subst hD
    linear_combination (1 - 2 * p ^ 2) * E₁ + (-2 * p * y) * E₂ + (-2 * p * w) * E₃ +
      (2 * φ * p + 2 * lam * w * (R ^ 2 * p) * 2 - 2 * c * p) * hs
  have hp1 : p ≤ 1 := by nlinarith
  have h2 : 0 < 2 * w * (R * q - p) := by
    have : 0 < R * q - p := by linarith
    positivity
  have h3 := mul_nonneg hlam h2.le
  have h4 := mul_nonneg (neg_nonneg.2 hc) hp.le
  exact ⟨(mul_eq_zero.1 (by linarith : lam * (2 * w * (R * q - p)) = 0)).resolve_right h2.ne',
    (mul_eq_zero.1 (by linarith : c * p = 0)).resolve_right hp.ne'⟩

/-- In the band where `φ = (h - R y) / q` and `G = (R - 1/R) / (2 q)`, the field is the image of
the left-invariant combing of the 3-sphere, and off the surface it is no positive multiple of
the direction of the fan lines. -/
theorem fan_model (hc : h ^ 2 + q ^ 2 = 1) (hq : 0 < q) (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1)
    (hR : 0 < R) (hw : 0 < w) (hlam : 0 < lam)
    (hD : D = R ^ 2 + 1 - 2 * R * (q * p + h * y))
    (hφ : q * φ = h - R * y) (hG : 2 * q * R * G = R ^ 2 - 1)
    (E₁ : φ * p - w = lam * (2 * R * w * (q - R * p)))
    (E₂ : φ * y + G = lam * (2 * R * w * (h - R * y)))
    (E₃ : φ * w + p = lam * (D - 2 * R ^ 2 * w ^ 2)) : False := by
  have hk : 0 < 2 * q := by linarith
  have hn : ((R * y - h) / (2 * q)) ^ 2 + (R * p / (2 * q) - 1 / 2) ^ 2 + (R * w / (2 * q)) ^ 2 =
      D / (4 * q ^ 2) := by
    subst hD
    field_simp
    linear_combination 4 * R ^ 2 * hs + 4 * hc
  have m₁ : R * p / (2 * q) - 1 / 2 + D / (4 * q ^ 2) - 2 * ((R * y - h) / (2 * q)) ^ 2 =
      R / (2 * q) * (φ * y + G) := by
    subst hD
    field_simp
    linear_combination (-4 * R * y) * hφ + (-2) * hG + (-4) * hc
  have m₂ : -(R * w / (2 * q)) - (R * y - h) / (2 * q) -
      2 * ((R * y - h) / (2 * q)) * (R * p / (2 * q) - 1 / 2) =
        R / (2 * q) * (φ * p - w) := by
    field_simp
    linear_combination (-R * p) * hφ
  have m₃ : 1 / 2 + (R * p / (2 * q) - 1 / 2) -
      2 * ((R * y - h) / (2 * q)) * (R * w / (2 * q)) = R / (2 * q) * (φ * w + p) := by
    field_simp
    linear_combination (-R * w) * hφ
  refine fan_model_chart (X := (R * y - h) / (2 * q)) (s := R * p / (2 * q) - 1 / 2)
    (Z := R * w / (2 * q)) (n := D / (4 * q ^ 2)) (μ := lam * (2 * q * R)) hn.symm
    (by positivity) (by positivity) ?_ ?_ ?_
  · rw [m₁, E₂]
    field_simp
    ring
  · rw [m₂, E₁]
    field_simp
    ring
  · rw [m₃, E₃]
    field_simp
    ring

end Kuperberg.SphereCircle

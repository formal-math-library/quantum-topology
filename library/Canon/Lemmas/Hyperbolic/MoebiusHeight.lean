/-
Heights of points of hyperbolic 3-space under the Möbius action: matrices fixing the point at
infinity and the images of the horoball of height one.
-/
import Canon.Lemmas.Hyperbolic.GeodesicLine

/-!
# Heights under the Möbius action

The Poincaré extension of a matrix `!![a, b; c, d]` of `SL(2, ℂ)` fixes the point at infinity
exactly when `c = 0`. Such a matrix acts by `(z, t) ↦ (a² z + a b, |a|² t)`, so it maps the
closed horoball `{(z, t) | 1 ≤ t}` onto the closed horoball `{(z, t) | |a|² ≤ t}`; a matrix with
`c ≠ 0` maps it to heights at most `1 / |c|²`, and the open horoball `{(z, t) | 1 < t}` below
this height.

* `Hyperbolic.smul_t_of_lower_left_eq_zero`, `Hyperbolic.smul_z_of_lower_left_eq_zero`: the
  action of an upper triangular matrix.
* `Hyperbolic.image_smul_setOf_one_le_t`: the image of the closed horoball of height one.
* `Hyperbolic.lower_left_eq_zero_of_forall_smul_t_eq`: a matrix conjugating a horizontal
  translation to a map that preserves heights is upper triangular.
* `Hyperbolic.smul_t_le_of_lower_left_ne_zero`, `Hyperbolic.smul_t_lt_of_lower_left_ne_zero`: the
  height bounds for `c ≠ 0`.
* `Hyperbolic.image_smul_setOf_one_le_t_of_lower_left_ne_zero`: for `c ≠ 0` the image of the closed
  horoball of height one is the closed Euclidean ball of radius `1 / (2 |c|²)` that touches the
  boundary plane at `a / c`.

All statements are about explicit subsets and coordinates.
-/

open ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- For a matrix of `SL(2, ℂ)` with vanishing lower left entry the diagonal entries are inverse to
each other. -/
theorem diag_mul_eq_one_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) : g 0 0 * g 1 1 = 1 := by
  have h := Geodesic.det_eq g
  rw [hc, mul_zero, sub_zero] at h
  exact h

/-- The Poincaré extension of an upper triangular matrix multiplies heights by `|a|²`, where `a`
is the upper left entry. -/
theorem smul_t_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0)
    (p : UpperHalfSpace) : (g • p).t = Complex.normSq (g 0 0) * p.t := by
  have h := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hn : Complex.normSq (g 0 0) * Complex.normSq (g 1 1) = 1 := by
    rw [← Complex.normSq_mul, h, Complex.normSq_one]
  have hd : Complex.normSq (g 1 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn
    exact zero_ne_one hn
  rw [Geodesic.smul_t, hc, zero_mul, zero_add, Complex.normSq_zero, zero_mul, add_zero]
  field_simp
  linear_combination (-p.t) * hn

/-- The Poincaré extension of an upper triangular matrix `!![a, b; 0, a⁻¹]` acts on the complex
coordinate by `z ↦ a² z + a b`. -/
theorem smul_z_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0)
    (p : UpperHalfSpace) : (g • p).z = g 0 0 ^ 2 * p.z + g 0 0 * g 0 1 := by
  have h := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hd : g 1 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have hn : ((Complex.normSq (g 1 1) : ℝ) : ℂ) = g 1 1 * conj (g 1 1) := Complex.mul_conj _ ▸ rfl
  rw [Geodesic.smul_z, hc, zero_mul, zero_add, map_zero, mul_zero, zero_mul, add_zero,
    Complex.normSq_zero, zero_mul, add_zero, hn]
  have hd' : conj (g 1 1) ≠ 0 := by simpa using hd
  field_simp
  linear_combination (-(g 0 0 * p.z + g 0 1)) * h

/-- The inverse of an upper triangular matrix of `SL(2, ℂ)` is upper triangular. -/
theorem inv_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 1 0 = 0 := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  simp [hc]

/-- The upper left entry of the inverse of a matrix of `SL(2, ℂ)` is its lower right entry. -/
theorem inv_upper_left (g : SpecialLinearGroup (Fin 2) ℂ) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 0 0 = g 1 1 := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  simp

/-- The Poincaré extension of an upper triangular matrix with upper left entry `a` maps the
closed horoball `{(z, t) | 1 ≤ t}` onto the closed horoball `{(z, t) | |a|² ≤ t}`. -/
theorem image_smul_setOf_one_le_t (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0) :
    (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} = {p | Complex.normSq (g 0 0) ≤ p.t} := by
  have h := diag_mul_eq_one_of_lower_left_eq_zero g hc
  have hn : Complex.normSq (g 0 0) * Complex.normSq (g 1 1) = 1 := by
    rw [← Complex.normSq_mul, h, Complex.normSq_one]
  have ha : 0 < Complex.normSq (g 0 0) := by
    apply Complex.normSq_pos.2
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change Complex.normSq (g 0 0) ≤ (g • p).t
    rw [smul_t_of_lower_left_eq_zero g hc]
    have hp' : 1 ≤ p.t := hp
    nlinarith
  · intro hq
    have hq' : Complex.normSq (g 0 0) ≤ q.t := hq
    refine ⟨g⁻¹ • q, ?_, by simp⟩
    change 1 ≤ (g⁻¹ • q).t
    rw [smul_t_of_lower_left_eq_zero _ (inv_lower_left_eq_zero g hc), inv_upper_left]
    have hb : 0 < Complex.normSq (g 1 1) := by
      by_contra hb
      have : Complex.normSq (g 1 1) = 0 := le_antisymm (not_lt.1 hb) (Complex.normSq_nonneg _)
      rw [this, mul_zero] at hn
      exact zero_ne_one hn
    nlinarith

/-- If the heights of the images under a matrix `g` of `SL(2, ℂ)` do not change when the points
are first translated horizontally by a fixed nonzero complex number, then `g` is upper
triangular: it fixes the point at infinity. -/
theorem lower_left_eq_zero_of_forall_smul_t_eq (g : SpecialLinearGroup (Fin 2) ℂ) {w : ℂ}
    (hw : w ≠ 0)
    (h : ∀ p : UpperHalfSpace, (g • UpperHalfSpace.mk (p.z + w) p.t p.t_pos).t = (g • p).t) :
    g 1 0 = 0 := by
  by_contra hc
  have hpos : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.2 hc
  have h1 := h (UpperHalfSpace.mk (-(g 1 1) / g 1 0) 1 one_pos)
  rw [Geodesic.smul_t, Geodesic.smul_t] at h1
  simp only [mk_z, mk_t] at h1
  have e1 : g 1 0 * (-(g 1 1) / g 1 0 + w) + g 1 1 = g 1 0 * w := by
    field_simp
    ring
  have e2 : g 1 0 * (-(g 1 1) / g 1 0) + g 1 1 = 0 := by
    field_simp
    ring
  rw [e1, e2, Complex.normSq_zero, zero_add, one_pow, mul_one] at h1
  have hw' : 0 < Complex.normSq (g 1 0 * w) := Complex.normSq_pos.2 (mul_ne_zero hc hw)
  have h2 : Complex.normSq (g 1 0 * w) + Complex.normSq (g 1 0) = Complex.normSq (g 1 0) := by
    have h3 := one_div_one_div (Complex.normSq (g 1 0 * w) + Complex.normSq (g 1 0))
    rw [h1, one_div_one_div] at h3
    exact h3.symm
  linarith

/-- A matrix of `SL(2, ℂ)` that does not fix the point at infinity maps the horoball
`{(z, t) | 1 < t}` below the height `1 / |c|²`, where `c` is its lower left entry. -/
theorem smul_t_lt_of_lower_left_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0)
    (p : UpperHalfSpace) (hp : 1 < p.t) : (g • p).t < 1 / Complex.normSq (g 1 0) := by
  have hpos : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.2 hc
  have hnn := Complex.normSq_nonneg (g 1 0 * p.z + g 1 1)
  rw [Geodesic.smul_t, div_lt_div_iff₀ (by positivity) hpos]
  nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < p.t)]

/-- A matrix of `SL(2, ℂ)` that does not fix the point at infinity maps the closed horoball
`{(z, t) | 1 ≤ t}` to heights at most `1 / |c|²`, where `c` is its lower left entry. -/
theorem smul_t_le_of_lower_left_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0)
    (p : UpperHalfSpace) (hp : 1 ≤ p.t) : (g • p).t ≤ 1 / Complex.normSq (g 1 0) := by
  have hpos : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.2 hc
  have hnn := Complex.normSq_nonneg (g 1 0 * p.z + g 1 1)
  rw [Geodesic.smul_t, div_le_div_iff₀ (by positivity) hpos]
  nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < p.t)]

/-- The lower left entry of the inverse of a matrix of `SL(2, ℂ)` is the negative of its lower
left entry. -/
theorem inv_lower_left (g : SpecialLinearGroup (Fin 2) ℂ) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 1 0 = -g 1 0 := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  simp

/-- The lower right entry of the inverse of a matrix of `SL(2, ℂ)` is its upper left entry. -/
theorem inv_lower_right (g : SpecialLinearGroup (Fin 2) ℂ) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  simp

/-- A matrix `!![a, b; c, d]` of `SL(2, ℂ)` with `c ≠ 0` maps the closed horoball
`{(z, t) | 1 ≤ t}` onto the closed Euclidean ball of radius `1 / (2 |c|²)` that touches the
boundary plane at the point `a / c`, the image of the point at infinity. -/
theorem image_smul_setOf_one_le_t_of_lower_left_ne_zero (g : SpecialLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 ≠ 0) :
    (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} =
      {p | Complex.normSq (p.z - g 0 0 / g 1 0) + (p.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 ≤
        (1 / (2 * Complex.normSq (g 1 0))) ^ 2} := by
  have hN : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.2 hc
  ext q
  have hq := q.t_pos
  have hmem : q ∈ (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} ↔ 1 ≤ (g⁻¹ • q).t :=
    ⟨by rintro ⟨p, hp, rfl⟩; rwa [inv_smul_smul], fun h => ⟨g⁻¹ • q, h, smul_inv_smul g q⟩⟩
  rw [hmem, Geodesic.smul_t, inv_lower_left, inv_lower_right, Complex.normSq_neg]
  have e : Complex.normSq (-g 1 0 * q.z + g 0 0) =
      Complex.normSq (g 1 0) * Complex.normSq (q.z - g 0 0 / g 1 0) := by
    have e' : -g 1 0 * q.z + g 0 0 = -(g 1 0 * (q.z - g 0 0 / g 1 0)) := by
      field_simp
      ring
    rw [e', Complex.normSq_neg, Complex.normSq_mul]
  have hD : 0 < Complex.normSq (-g 1 0 * q.z + g 0 0) + Complex.normSq (g 1 0) * q.t ^ 2 := by
    have := Complex.normSq_nonneg (-g 1 0 * q.z + g 0 0)
    positivity
  rw [le_div_iff₀ hD, e, one_mul]
  change _ ↔ Complex.normSq (q.z - g 0 0 / g 1 0) +
    (q.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 ≤ (1 / (2 * Complex.normSq (g 1 0))) ^ 2
  constructor
  · intro h
    have h1 : Complex.normSq (q.z - g 0 0 / g 1 0) + q.t ^ 2 ≤ q.t / Complex.normSq (g 1 0) := by
      rw [le_div_iff₀ hN]
      linarith
    have e2 : (q.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 =
        q.t ^ 2 - q.t / Complex.normSq (g 1 0) + (1 / (2 * Complex.normSq (g 1 0))) ^ 2 := by
      field_simp
      ring
    rw [e2]
    linarith
  · intro h
    have e2 : (q.t - 1 / (2 * Complex.normSq (g 1 0))) ^ 2 =
        q.t ^ 2 - q.t / Complex.normSq (g 1 0) + (1 / (2 * Complex.normSq (g 1 0))) ^ 2 := by
      field_simp
      ring
    rw [e2] at h
    have h1 : Complex.normSq (q.z - g 0 0 / g 1 0) + q.t ^ 2 ≤ q.t / Complex.normSq (g 1 0) := by
      linarith
    rw [le_div_iff₀ hN] at h1
    linarith

end Hyperbolic

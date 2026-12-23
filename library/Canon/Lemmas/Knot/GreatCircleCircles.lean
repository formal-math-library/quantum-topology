/-
The meridian and parallel circles of the standard tubes of the great circle, in coordinates.
-/
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Knot.SphereTube

/-!
# The circles of the standard tubes of the great circle

The `k` times twisted standard tube of the great circle `t ↦ (e^{it}, 0)` of the 3-sphere is
`(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)`.  In the coordinates `x₀, …, x₃` of `ℝ⁴`, with
`z₁ = x₀ + i x₁` and `z₂ = x₂ + i x₃`:

* `Knot.SphereTube.closedTube_tube_zero`: the solid torus of the standard tube is `|z₂|² ≤ 1/2`;
* `Knot.SphereTube.carrier_meridian_tube`: the meridian circle of every one of these tubes is
  `{(1, w) / √2 : |w| = 1}`;
* `Knot.SphereTube.carrier_parallel_tube_zero`, `Knot.SphereTube.carrier_parallel_tube_one`: the
  parallel circles of the standard tube and of the once twisted tube are `{(z, 1) / √2}` and
  `{(z, z) / √2}`.
-/

open scoped Manifold
open Metric

namespace Knot.SphereTube

/-- A point of the plane on the unit circle is `(cos θ, sin θ)` for some angle `θ`. -/
private theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hn
  exact ⟨θ, by simpa using congrArg Complex.re hθ, by simpa using congrArg Complex.im hθ⟩

/-- The normalising factor of the standard tubes is `√2` on the boundary torus. -/
private theorem rho_of_norm_eq_one {p : ℝ × ℂ} (h : ‖p.2‖ = 1) : rho p = √2 := by
  unfold rho
  rw [h]
  norm_num

/-- The meridian circle of each standard tube of the great circle `t ↦ (e^{it}, 0)` is the
circle `{(1, w) / √2 : |w| = 1}` of the Clifford torus. -/
theorem carrier_meridian_tube (k : ℤ) :
    ((tube k).meridian 0).carrier =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 1 / √2 ∧ x.1 1 = 0} := by
  rw [Tube.carrier_meridian]
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    obtain rfl : t = 0 := ht
    have hρ : rho ((0 : ℝ), w) = √2 := rho_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hw)
    refine ⟨?_, ?_⟩
    · show tubeFun k (0, w) 0 = 1 / √2
      rw [tubeFun_apply_zero, hρ]
      simp
    · show tubeFun k (0, w) 1 = 0
      rw [tubeFun_apply_one]
      simp
  · rintro ⟨h0, h1⟩
    have hs := sum_sq_apply_sphere x
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2' : (√2 : ℝ) ≠ 0 := by positivity
    rw [h0, h1] at hs
    have hs' : x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 := by
      have : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, h2]; norm_num
      linarith
    have hw : ‖(⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have hρ : rho ((0 : ℝ), (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ)) = √2 := rho_of_norm_eq_one hw
    have htw : twist k ((0 : ℝ), (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ)) = ⟨√2 * x.1 2, √2 * x.1 3⟩ := by
      unfold twist
      simp
    refine ⟨(0, ⟨√2 * x.1 2, √2 * x.1 3⟩), ⟨rfl, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
    refine sphere_ext_apply ?_ ?_ ?_ ?_
    · show tubeFun k _ 0 = _
      rw [tubeFun_apply_zero, hρ, h0]
      simp
    · show tubeFun k _ 1 = _
      rw [tubeFun_apply_one, h1]
      simp
    · show tubeFun k _ 2 = _
      rw [tubeFun_apply_two, hρ, htw]
      field_simp
    · show tubeFun k _ 3 = _
      rw [tubeFun_apply_three, hρ, htw]
      field_simp

/-- The parallel circle of the standard tube of the great circle `t ↦ (e^{it}, 0)` is the circle
`{(z, 1) / √2 : |z| = 1}` of the Clifford torus. -/
theorem carrier_parallel_tube_zero :
    ((tube 0).parallel 0).carrier =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 1 / √2 ∧ x.1 3 = 0} := by
  rw [Tube.carrier_parallel]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℝ) ≠ 0 := by positivity
  have hρ : ∀ t : ℝ, rho (t, (1 : ℂ)) = √2 := fun t => rho_of_norm_eq_one norm_one
  have htw : ∀ t : ℝ, twist 0 (t, (1 : ℂ)) = 1 := fun t => by
    unfold twist
    simp
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain rfl : w = 1 := hw
    refine ⟨?_, ?_⟩
    · show tubeFun 0 (t, 1) 2 = 1 / √2
      rw [tubeFun_apply_two, hρ, htw]
      simp
    · show tubeFun 0 (t, 1) 3 = 0
      rw [tubeFun_apply_three, htw]
      simp
  · rintro ⟨h0, h1⟩
    have hs := sum_sq_apply_sphere x
    rw [h0, h1] at hs
    have hs' : (√2 * x.1 0) ^ 2 + (√2 * x.1 1) ^ 2 = 1 := by
      have : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, h2]; norm_num
      nlinarith
    obtain ⟨θ, hc, hsn⟩ := exists_cos_sin hs'
    refine ⟨(θ, 1), ⟨Set.mem_univ _, rfl⟩, ?_⟩
    refine sphere_ext_apply ?_ ?_ ?_ ?_
    · show tubeFun 0 _ 0 = _
      rw [tubeFun_apply_zero, hρ, hc]
      field_simp
    · show tubeFun 0 _ 1 = _
      rw [tubeFun_apply_one, hρ, hsn]
      field_simp
    · show tubeFun 0 _ 2 = _
      rw [tubeFun_apply_two, hρ, htw, h0]
      simp
    · show tubeFun 0 _ 3 = _
      rw [tubeFun_apply_three, htw, h1]
      simp

/-- The parallel circle of the once twisted standard tube of the great circle is the diagonal
circle `{(z, z) / √2 : |z| = 1}` of the Clifford torus. -/
theorem carrier_parallel_tube_one :
    ((tube 1).parallel 0).carrier =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = x.1 0 ∧ x.1 3 = x.1 1} := by
  rw [Tube.carrier_parallel]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℝ) ≠ 0 := by positivity
  have hρ : ∀ t : ℝ, rho (t, (1 : ℂ)) = √2 := fun t => rho_of_norm_eq_one norm_one
  have htw : ∀ t : ℝ, twist 1 (t, (1 : ℂ)) = Complex.exp (t * Complex.I) := fun t => by
    unfold twist
    simp
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain rfl : w = 1 := hw
    refine ⟨?_, ?_⟩
    · show tubeFun 1 (t, 1) 2 = tubeFun 1 (t, 1) 0
      rw [tubeFun_apply_two, tubeFun_apply_zero, htw, Complex.exp_ofReal_mul_I_re]
    · show tubeFun 1 (t, 1) 3 = tubeFun 1 (t, 1) 1
      rw [tubeFun_apply_three, tubeFun_apply_one, htw, Complex.exp_ofReal_mul_I_im]
  · rintro ⟨h0, h1⟩
    have hs := sum_sq_apply_sphere x
    rw [h0, h1] at hs
    have hs' : (√2 * x.1 0) ^ 2 + (√2 * x.1 1) ^ 2 = 1 := by nlinarith
    obtain ⟨θ, hc, hsn⟩ := exists_cos_sin hs'
    refine ⟨(θ, 1), ⟨Set.mem_univ _, rfl⟩, ?_⟩
    refine sphere_ext_apply ?_ ?_ ?_ ?_
    · show tubeFun 1 _ 0 = _
      rw [tubeFun_apply_zero, hρ, hc]
      field_simp
    · show tubeFun 1 _ 1 = _
      rw [tubeFun_apply_one, hρ, hsn]
      field_simp
    · show tubeFun 1 _ 2 = _
      rw [tubeFun_apply_two, hρ, htw, Complex.exp_ofReal_mul_I_re, hc, h0]
      field_simp
    · show tubeFun 1 _ 3 = _
      rw [tubeFun_apply_three, hρ, htw, Complex.exp_ofReal_mul_I_im, hsn, h1]
      field_simp

/-- The solid torus of the standard tube of the great circle `t ↦ (e^{it}, 0)` is the set of
the points `(z₁, z₂)` of the 3-sphere with `|z₂|² ≤ 1/2`. -/
theorem closedTube_tube_zero :
    (tube 0).closedTube =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2} := by
  have htw : ∀ p : ℝ × ℂ, twist 0 p = p.2 := fun p => by
    unfold twist
    simp
  ext x
  constructor
  · intro hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := Set.mem_iUnion.1 hx
    have hw1 : ‖w‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hw
      nlinarith [norm_nonneg w]
    have hρ := rho_sq (t, w)
    have hρ0 := rho_pos (t, w)
    have hsq := twist_re_sq_add_im_sq 0 (t, w)
    show tubeFun 0 (t, w) 2 ^ 2 + tubeFun 0 (t, w) 3 ^ 2 ≤ 1 / 2
    rw [tubeFun_apply_two, tubeFun_apply_three, mul_pow, mul_pow, ← mul_add, hsq, inv_pow, hρ]
    rw [inv_mul_le_iff₀ (by positivity)]
    show ‖w‖ ^ 2 ≤ (1 + ‖w‖ ^ 2) * (1 / 2)
    linarith
  · intro hx
    have hx' : x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2 := hx
    have hs := sum_sq_apply_sphere x
    set R := x.1 0 ^ 2 + x.1 1 ^ 2 with hR
    have hR0 : 1 / 2 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    set r := √R with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hRpos
    have hrr : r ^ 2 = R := Real.sq_sqrt hRpos.le
    have hcs : (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hrr, ← hR]
      exact div_self hRpos.ne'
    obtain ⟨θ, hc, hsn⟩ := exists_cos_sin hcs
    have hn : ‖(⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)‖ ^ 2 = (x.1 2 ^ 2 + x.1 3 ^ 2) / R := by
      rw [Complex.sq_norm, Complex.normSq_mk, ← hrr]
      field_simp
    have hw : (⟨x.1 2 / r, x.1 3 / r⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, hn, one_pow,
        div_le_one hRpos]
      linarith
    have hρ : rho (θ, (⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)) = r⁻¹ := by
      unfold rho
      rw [show (θ, (⟨x.1 2 / r, x.1 3 / r⟩ : ℂ)).2 = ⟨x.1 2 / r, x.1 3 / r⟩ from rfl, hn]
      have h1 : 1 + (x.1 2 ^ 2 + x.1 3 ^ 2) / R = (r⁻¹) ^ 2 := by
        rw [inv_pow, hrr]
        field_simp
        linarith
      rw [h1, Real.sqrt_sq (by positivity)]
    refine Set.mem_iUnion.2 ⟨0, (θ, ⟨x.1 2 / r, x.1 3 / r⟩), ⟨Set.mem_univ _, hw⟩, ?_⟩
    refine sphere_ext_apply ?_ ?_ ?_ ?_
    · show tubeFun 0 _ 0 = _
      rw [tubeFun_apply_zero, hρ, hc]
      field_simp
    · show tubeFun 0 _ 1 = _
      rw [tubeFun_apply_one, hρ, hsn]
      field_simp
    · show tubeFun 0 _ 2 = _
      rw [tubeFun_apply_two, hρ, htw]
      field_simp
    · show tubeFun 0 _ 3 = _
      rw [tubeFun_apply_three, hρ, htw]
      field_simp

end Knot.SphereTube

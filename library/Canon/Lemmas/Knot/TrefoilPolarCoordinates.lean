/-
Polar coordinates of the 3-sphere near the Clifford torus, for the trefoil `T(2, 3)`: when two
coordinate points give the same point of the sphere, which points lie outside the tube of the
knot, and which points of the sphere have coordinates.
-/
import Canon.Lemmas.Knot.TorusKnotTube
import Canon.Lemmas.Knot.TubeTopology

/-!
# Polar coordinates near the Clifford torus for the trefoil

`Knot.TorusKnotTube.polar p q (t, c + i s)` is the point
`(cos (π/4 - s) e^{i(qt - pc)}, sin (π/4 - s) e^{i(pt + qc)})` of the unit sphere of `ℝ⁴ = ℂ²`.
For `(p, q) = (2, 3)` the map `(t, c) ↦ (3t - 2c, 2t + 3c)` has determinant `13`, so two
coordinate points with `|s| < π/4` give the same point of the sphere exactly when they differ by
an element of the lattice spanned by `(3, -2) · 2π/13` and `(2, 3) · 2π/13` in the `(t, c)`-plane.

## Main results

* `Knot.TorusKnotTube.polar_sq_add_sq`: the first complex coordinate of `polar p q (t, z)` has
  squared modulus `(1 + sin (2 Im z)) / 2`.
* `Knot.TorusKnotTube.polar_two_three_add`, `Knot.TorusKnotTube.polar_two_three_eq_imp`: the
  lattice of periods of `polar 2 3`.
* `Knot.TorusKnotTube.exists_bend_eq`, `Knot.TorusKnotTube.norm_bend_lt_iff`: the disc coordinate
  of the tube maps the open unit disc onto the open disc of radius `ε / √2`.
* `Knot.TorusKnotTube.polar_mem_exterior_iff`: the point `polar 2 3 (t, z)` lies in the exterior
  of the tube of the trefoil exactly when `z` stays at distance at least `ε / √2` from the real
  lattice `(2π/13) ℤ`.
* `Knot.TorusKnotTube.exists_polar_two_three_eq`: every point of the sphere off the two core
  circles has such coordinates.
-/

open Metric Real

namespace Knot.TorusKnotTube

/-- The squared modulus of the first complex coordinate of a point in the coordinates near the
Clifford torus: `cos² (π/4 - s) = (1 + sin 2s) / 2`. -/
theorem polar_sq_add_sq (p q : ℤ) (t : ℝ) (z : ℂ) :
    polar p q (t, z) 0 ^ 2 + polar p q (t, z) 1 ^ 2 = (1 + sin (2 * z.im)) / 2 := by
  have h1 := Real.cos_sq_add_sin_sq ((q : ℝ) * t - p * z.re)
  have h2 : cos (π / 4 - z.im) ^ 2 = (1 + sin (2 * z.im)) / 2 := by
    rw [Real.cos_sq, show 2 * (π / 4 - z.im) = π / 2 - 2 * z.im by ring, Real.cos_pi_div_two_sub]
    ring
  show (cos (π / 4 - z.im) * cos ((q : ℝ) * t - p * z.re)) ^ 2 +
    (cos (π / 4 - z.im) * sin ((q : ℝ) * t - p * z.re)) ^ 2 = _
  rw [mul_pow, mul_pow, ← mul_add, h1, mul_one, h2]

/-- The coordinates `polar 2 3` near the Clifford torus are unchanged when `(t, c)` moves by an
element of the lattice spanned by `(3, -2) · 2π/13` and `(2, 3) · 2π/13`. -/
theorem polar_two_three_add (t : ℝ) (z : ℂ) (m n : ℤ) :
    polar 2 3 (t + (3 * m + 2 * n) * (2 * π / 13),
      z + (((-2 * m + 3 * n) * (2 * π / 13) : ℝ) : ℂ)) = polar 2 3 (t, z) := by
  unfold polar
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
  rw [← torusPoint.add_int_mul_two_pi _ _ (((3 : ℤ) : ℝ) * t - ((2 : ℤ) : ℝ) * z.re)
    (((2 : ℤ) : ℝ) * t + ((3 : ℤ) : ℝ) * z.re) m n]
  congr 1 <;> push_cast <;> ring

/-- Two coordinate points with `|s| < π/4` that `polar 2 3` sends to the same point of the sphere
have the same `s`, and their `(t, c)` differ by an element of the lattice spanned by
`(3, -2) · 2π/13` and `(2, 3) · 2π/13`. -/
theorem polar_two_three_eq_imp {t t' : ℝ} {z z' : ℂ} (hz : |z.im| < π / 4)
    (hz' : |z'.im| < π / 4) (h : polar 2 3 (t, z) = polar 2 3 (t', z')) :
    z'.im = z.im ∧ ∃ m n : ℤ, t' - t = (3 * m + 2 * n) * (2 * π / 13) ∧
      z'.re - z.re = (-2 * m + 3 * n) * (2 * π / 13) := by
  have hA := abs_lt.1 hz
  have hA' := abs_lt.1 hz'
  have hpi := Real.pi_pos
  -- the radii give the imaginary parts
  have him : z'.im = z.im := by
    have e1 := polar_sq_add_sq 2 3 t z
    have e2 := polar_sq_add_sq 2 3 t' z'
    rw [h] at e1
    have hsin : sin (2 * z'.im) = sin (2 * z.im) := by linarith
    have := Real.injOn_sin ⟨by linarith [hA'.1], by linarith [hA'.2]⟩
      ⟨by linarith [hA.1], by linarith [hA.2]⟩ hsin
    linarith
  have hc : 0 < cos (π / 4 - z.im) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have hs : 0 < sin (π / 4 - z.im) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hA.2]) (by linarith [hA.1])
  -- the angles agree modulo `2π`
  unfold polar at h
  simp only at h
  rw [him, torusPoint.eq_iff] at h
  obtain ⟨a, ha⟩ := h.1.resolve_left hc.ne'
  obtain ⟨b, hb⟩ := h.2.resolve_left hs.ne'
  push_cast at ha hb
  refine ⟨him, -a, -b, ?_, ?_⟩
  · push_cast
    linear_combination (-3 / 13 : ℝ) * ha + (-2 / 13 : ℝ) * hb
  · push_cast
    linear_combination (2 / 13 : ℝ) * ha + (-3 / 13 : ℝ) * hb

/-- The disc coordinate of a point `(t, w)` of the tube has modulus less than `ε / √2` exactly
when `w` lies in the open unit disc. -/
theorem norm_bend_lt_iff (p q k : ℤ) (x : ℝ × ℂ) :
    ‖bend p q k x‖ < eps p q / √2 ↔ ‖x.2‖ < 1 := by
  have hε := eps_pos p q
  have hρ := SphereTube.rho_pos x
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρsq := SphereTube.rho_sq x
  rw [norm_bend, div_lt_div_iff₀ hρ h2, mul_assoc, mul_lt_mul_iff_right₀ hε]
  constructor
  · intro h
    have h3 : (‖x.2‖ * √2) ^ 2 < SphereTube.rho x ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [mul_pow, hsq2, hρsq] at h3
    have h4 : ‖x.2‖ ^ 2 < 1 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h4
  · intro h
    apply lt_of_pow_lt_pow_left₀ 2 hρ.le
    rw [mul_pow, hsq2, hρsq]
    have h4 : ‖x.2‖ ^ 2 < 1 := by
      have := pow_lt_pow_left₀ h (norm_nonneg _) (two_ne_zero)
      simpa using this
    linarith

/-- Every point of the open disc of radius `ε` is the disc coordinate of a point of the tube with
a given circle coordinate. -/
theorem exists_bend_eq (p q k : ℤ) (t : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < eps p q) :
    ∃ w : ℂ, bend p q k (t, w) = ζ := by
  have hε := eps_pos p q
  have hpos : 0 < eps p q ^ 2 - ‖ζ‖ ^ 2 := by
    have := pow_lt_pow_left₀ hζ (norm_nonneg _) (two_ne_zero)
    linarith
  set μ : ℝ := (√(eps p q ^ 2 - ‖ζ‖ ^ 2))⁻¹ with hμ
  have hμpos : 0 < μ := inv_pos.2 (Real.sqrt_pos.2 hpos)
  have hμsq : μ ^ 2 * (eps p q ^ 2 - ‖ζ‖ ^ 2) = 1 := by
    rw [hμ, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨(μ : ℂ) * (Complex.exp (-((k : ℂ) * t * Complex.I)) * ζ), ?_⟩
  have hnorm : ‖(μ : ℂ) * (Complex.exp (-((k : ℂ) * t * Complex.I)) * ζ)‖ = μ * ‖ζ‖ := by
    have he : ‖Complex.exp (-((k : ℂ) * t * Complex.I))‖ = 1 := by
      rw [show -((k : ℂ) * t * Complex.I) = ((-(k * t : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμpos]
  have hρ : SphereTube.rho (t, (μ : ℂ) * (Complex.exp (-((k : ℂ) * t * Complex.I)) * ζ))
      = eps p q * μ := by
    unfold SphereTube.rho
    simp only
    rw [hnorm]
    have h1 : 1 + (μ * ‖ζ‖) ^ 2 = (eps p q * μ) ^ 2 := by
      nlinarith [hμsq]
    rw [h1, Real.sqrt_sq (by positivity)]
  unfold bend SphereTube.twist
  simp only
  rw [hρ]
  have hexp : Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) *
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hεc : ((eps p q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hμc : ((μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  push_cast
  field_simp
  linear_combination ζ * hexp

/-- The point with coordinates `(t, z)` near the Clifford torus, `|Im z| < π/4`, lies in the
exterior of the tube of the trefoil `T(2, 3)` exactly when `z` is at distance at least `ε / √2`
from every point of the real lattice `(2π/13) ℤ`. -/
theorem polar_mem_exterior_iff (h : Int.gcd 2 3 = 1) (k : ℤ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ} {z : ℂ} (hz : |z.im| < π / 4)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) = polar 2 3 (t, z)) :
    x ∈ (tube 2 3 h k).exterior ↔
      ∀ j : ℤ, eps 2 3 / √2 ≤ ‖z - ((j * (2 * π / 13) : ℝ) : ℂ)‖ := by
  have hε := eps_pos 2 3
  have hεhalf := eps_le_half 2 3
  have h2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : eps 2 3 / √2 < eps 2 3 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  constructor
  · -- a lattice translate of `z` in the small disc gives a point of the open tube
    intro hext j
    by_contra hj
    rw [not_le] at hj
    set ζ : ℂ := z - ((j * (2 * π / 13) : ℝ) : ℂ) with hζ
    obtain ⟨w, hw⟩ := exists_bend_eq 2 3 k (t + (3 * (-j : ℤ) + 2 * (-j : ℤ)) * (2 * π / 13))
      (hj.trans hlt)
    have hw1 : ‖w‖ < 1 := by
      have := (norm_bend_lt_iff 2 3 k (t + (3 * (-j : ℤ) + 2 * (-j : ℤ)) * (2 * π / 13), w)).1
      rw [hw] at this
      exact this hj
    apply hext
    refine Set.mem_iUnion.2 ⟨0, (t + (3 * (-j : ℤ) + 2 * (-j : ℤ)) * (2 * π / 13), w),
      ⟨Set.mem_univ _, by simpa using hw1⟩, Subtype.ext ?_⟩
    rw [coe_tube, tubeFun_eq_polar, hx]
    simp only
    rw [hw, hζ, ← polar_two_three_add t z (-j) (-j)]
    congr 2
    push_cast
    ring
  · -- a point of the open tube gives a lattice translate of `z` in the small disc
    intro hall hopen
    obtain ⟨i, ⟨t', w⟩, ⟨-, hw⟩, hT⟩ := Set.mem_iUnion.1 hopen
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hpol : polar 2 3 (t, z) = polar 2 3 (t', bend 2 3 k (t', w)) := by
      rw [← hx, ← hT, coe_tube, tubeFun_eq_polar]
    have hb : ‖bend 2 3 k (t', w)‖ < eps 2 3 / √2 := (norm_bend_lt_iff 2 3 k (t', w)).2 hw1
    have hbim : |(bend 2 3 k (t', w)).im| < π / 4 := by
      have := abs_im_bend_lt 2 3 k (t', w)
      linarith [Real.two_le_pi]
    obtain ⟨him, m, n, -, hre⟩ := polar_two_three_eq_imp hz hbim hpol
    have hj := hall (2 * m - 3 * n)
    have heq : z - (((2 * m - 3 * n : ℤ) * (2 * π / 13) : ℝ) : ℂ) = bend 2 3 k (t', w) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re]
        push_cast
        linarith
      · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact him.symm
    rw [heq] at hj
    exact absurd hb (not_lt.2 hj)

/-- Every point of the unit sphere of `ℝ⁴ = ℂ²` at which neither complex coordinate vanishes has
coordinates `(t, z)` near the Clifford torus with `|Im z| < π/4`. -/
theorem exists_polar_two_three_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : 0 < x.1 0 ^ 2 + x.1 1 ^ 2) (hx' : x.1 0 ^ 2 + x.1 1 ^ 2 < 1) :
    ∃ (t : ℝ) (z : ℂ), |z.im| < π / 4 ∧
      (x : EuclideanSpace ℝ (Fin 4)) = polar 2 3 (t, z) := by
  -- the point has norm one
  have hn : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have h2 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [h1] at h2
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
    linarith
  have hx2 : 0 < x.1 2 ^ 2 + x.1 3 ^ 2 := by linarith
  -- the two radii
  set r : ℝ := √(x.1 0 ^ 2 + x.1 1 ^ 2) with hr
  set r' : ℝ := √(x.1 2 ^ 2 + x.1 3 ^ 2) with hr'
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hr'0 : 0 < r' := Real.sqrt_pos.2 hx2
  have hrsq : r ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := Real.sq_sqrt hx.le
  have hr1 : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by rw [hrsq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  -- the angle of the radii
  have hcosA : cos (arccos r) = r := Real.cos_arccos (by linarith) hr1.le
  have hsinA : sin (arccos r) = r' := by
    rw [Real.sin_arccos, hr', hrsq]
    congr 1
    linarith
  have hA0 : 0 < arccos r := Real.arccos_pos.2 hr1
  have hA1 : arccos r < π / 2 := Real.arccos_lt_pi_div_two.2 hr0
  -- the angles of the two complex coordinates
  have hnorm₁ : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = r := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hnorm₂ : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ = r' := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hne₁ : (⟨x.1 0, x.1 1⟩ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm₁]
    exact hr0.ne'
  have hne₂ : (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm₂]
    exact hr'0.ne'
  set α : ℝ := Complex.arg ⟨x.1 0, x.1 1⟩ with hα
  set β : ℝ := Complex.arg ⟨x.1 2, x.1 3⟩ with hβ
  have h0 : r * cos α = x.1 0 := by
    rw [hα, Complex.cos_arg hne₁, hnorm₁]
    field_simp
  have h1 : r * sin α = x.1 1 := by
    rw [hα, Complex.sin_arg, hnorm₁]
    field_simp
  have h2 : r' * cos β = x.1 2 := by
    rw [hβ, Complex.cos_arg hne₂, hnorm₂]
    field_simp
  have h3 : r' * sin β = x.1 3 := by
    rw [hβ, Complex.sin_arg, hnorm₂]
    field_simp
  refine ⟨(3 * α + 2 * β) / 13, ⟨(-2 * α + 3 * β) / 13, π / 4 - arccos r⟩, ?_, ?_⟩
  · show |π / 4 - arccos r| < π / 4
    rw [abs_lt]
    constructor <;> linarith
  · have e1 : ((3 : ℤ) : ℝ) * ((3 * α + 2 * β) / 13) - ((2 : ℤ) : ℝ) * ((-2 * α + 3 * β) / 13)
        = α := by push_cast; ring
    have e2 : ((2 : ℤ) : ℝ) * ((3 * α + 2 * β) / 13) + ((3 : ℤ) : ℝ) * ((-2 * α + 3 * β) / 13)
        = β := by push_cast; ring
    have e3 : π / 4 - (π / 4 - arccos r) = arccos r := by ring
    unfold polar
    simp only
    rw [e1, e2, e3, hcosA, hsinA, euclidean_four_ext_iff]
    simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three]
    exact ⟨h0.symm, h1.symm, h2.symm, h3.symm⟩

end Knot.TorusKnotTube

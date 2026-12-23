/-
An explicit tube of the torus knot in the 3-sphere.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TorusPoint

/-!
# Tubes of the torus knots in the 3-sphere

The torus knot `T(p, q)` is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2` on the Clifford torus of the
unit sphere of `ℝ⁴ = ℂ²`.  Near the Clifford torus the sphere has the coordinates
`(s, a, b) ↦ (cos (π/4 - s) e^{ia}, sin (π/4 - s) e^{ib})`, in which the Clifford torus is `s = 0`
and the knot is the line `(a, b) = (q t, p t)`.  A tube of the knot is obtained by moving from
the point of parameter `t` by `c` in the direction `(-p, q)` of the torus and by `s` across it,
where `c + i s` runs over a small disc: for an integer `k` the map

`(t, w) ↦ (cos (π/4 - s) e^{i(qt - pc)}, sin (π/4 - s) e^{i(pt + qc)})`,
`c + i s = ε e^{ikt} w / √(1 + |w|²)`, `ε = 1 / (2 (p² + q² + 1))`,

of `ℝ × ℂ` into the sphere is a tubular neighbourhood of `T(p, q)`.  For `k = 0` its parallel is a
push-off of the knot inside the Clifford torus; in general the tube is twisted `k` more times
around the knot.

This file proves that these maps are smooth, periodic, injective modulo the period and have
injective differential, and packages them as values of `Knot.Tube`.

## Main results

* `Knot.TorusKnotTube.tubeFun`, `Knot.TorusKnotTube.tubeMap`: the map, into `ℝ⁴` and into the
  sphere.
* `Knot.TorusKnotTube.tube`: the tube of the torus knot `T(p, q)` twisted `k` times.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot.TorusKnotTube

/-- The radius `1 / (2 (p² + q² + 1))` of the tube of the torus knot `T(p, q)`, in the
coordinates `(s, a, b)` of the sphere. -/
def eps (p q : ℤ) : ℝ := 1 / (2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 + 1))

/-- The disc coordinate `c + i s = ε e^{ikt} w / √(1 + |w|²)` of the point `(t, w)`: the real
part is the displacement along the Clifford torus and the imaginary part the displacement across
it. -/
def bend (p q k : ℤ) (x : ℝ × ℂ) : ℂ :=
  ((eps p q / SphereTube.rho x : ℝ) : ℂ) * SphereTube.twist k x

/-- The tube of the torus knot `T(p, q)` twisted `k` times, as a map into `ℝ⁴`:
`(t, w) ↦ (cos (π/4 - s) e^{i(qt - pc)}, sin (π/4 - s) e^{i(pt + qc)})` with `c + i s` the disc
coordinate `bend p q k (t, w)`. -/
def tubeFun (p q k : ℤ) (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (cos (π / 4 - (bend p q k x).im)) (sin (π / 4 - (bend p q k x).im))
    (q * x.1 - p * (bend p q k x).re) (p * x.1 + q * (bend p q k x).re)

/-- The radius of the tube is positive. -/
theorem eps_pos (p q : ℤ) : 0 < eps p q := by
  unfold eps; positivity

/-- The radius of the tube is at most one half. -/
theorem eps_le_half (p q : ℤ) : eps p q ≤ 1 / 2 := by
  unfold eps
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]

/-- The product of the radius of the tube with `p² + q²` is less than one half. -/
theorem eps_mul_lt_half (p q : ℤ) : eps p q * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) < 1 / 2 := by
  unfold eps
  rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The modulus of the disc coordinate: `ε |w| / √(1 + |w|²)`. -/
theorem norm_bend (p q k : ℤ) (x : ℝ × ℂ) :
    ‖bend p q k x‖ = eps p q * ‖x.2‖ / SphereTube.rho x := by
  unfold bend
  rw [norm_mul, SphereTube.norm_twist, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (eps_pos p q) (SphereTube.rho_pos x))]
  ring

/-- The disc coordinate stays in the open disc of radius `ε`. -/
theorem norm_bend_lt (p q k : ℤ) (x : ℝ × ℂ) : ‖bend p q k x‖ < eps p q := by
  rw [norm_bend, mul_div_assoc]
  have h1 : ‖x.2‖ / SphereTube.rho x < 1 := by
    rw [div_lt_one (SphereTube.rho_pos x)]
    apply lt_of_pow_lt_pow_left₀ 2 (SphereTube.rho_pos x).le
    rw [SphereTube.rho_sq]
    linarith
  calc eps p q * (‖x.2‖ / SphereTube.rho x) < eps p q * 1 :=
        mul_lt_mul_of_pos_left h1 (eps_pos p q)
    _ = eps p q := mul_one _

/-- The displacement across the Clifford torus is less than `ε` in absolute value. -/
theorem abs_im_bend_lt (p q k : ℤ) (x : ℝ × ℂ) : |(bend p q k x).im| < eps p q :=
  lt_of_le_of_lt (Complex.abs_im_le_norm _) (norm_bend_lt p q k x)

/-- The displacement along the Clifford torus is less than `ε` in absolute value. -/
theorem abs_re_bend_lt (p q k : ℤ) (x : ℝ × ℂ) : |(bend p q k x).re| < eps p q :=
  lt_of_le_of_lt (Complex.abs_re_le_norm _) (norm_bend_lt p q k x)

/-- The angle `π/4 - s` of the radii of a point of the tube lies strictly between `0` and
`π/2`. -/
theorem angle_mem_Ioo (p q k : ℤ) (x : ℝ × ℂ) :
    π / 4 - (bend p q k x).im ∈ Set.Ioo 0 (π / 2) := by
  have h1 := abs_lt.1 (abs_im_bend_lt p q k x)
  have h2 := eps_le_half p q
  have h3 := Real.two_le_pi
  constructor <;> linarith [h1.1, h1.2]

/-- The first radius of a point of the tube is positive. -/
theorem cos_angle_pos (p q k : ℤ) (x : ℝ × ℂ) : 0 < cos (π / 4 - (bend p q k x).im) := by
  have h := angle_mem_Ioo p q k x
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩

/-- The second radius of a point of the tube is positive. -/
theorem sin_angle_pos (p q k : ℤ) (x : ℝ × ℂ) : 0 < sin (π / 4 - (bend p q k x).im) := by
  have h := angle_mem_Ioo p q k x
  exact Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos])

/-- The tube takes its values in the unit sphere. -/
theorem tubeFun_mem_sphere (p q k : ℤ) (x : ℝ × ℂ) :
    tubeFun p q k x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  torusPoint.mem_sphere _ _ (Real.cos_sq_add_sin_sq _)

/-- The disc coordinate is a smooth function. -/
theorem contDiff_bend (p q k : ℤ) : ContDiff ℝ ∞ (bend p q k) := by
  unfold bend
  refine ContDiff.mul ?_ (SphereTube.contDiff_twist k)
  refine Complex.ofRealCLM.contDiff.comp ?_
  exact contDiff_const.div SphereTube.contDiff_rho (fun x => (SphereTube.rho_pos x).ne')

/-- The tube is a smooth map into `ℝ⁴`. -/
theorem contDiff_tubeFun (p q k : ℤ) : ContDiff ℝ ∞ (tubeFun p q k) := by
  have hre : ContDiff ℝ ∞ fun x => (bend p q k x).re :=
    Complex.reCLM.contDiff.comp (contDiff_bend p q k)
  have him : ContDiff ℝ ∞ fun x => (bend p q k x).im :=
    Complex.imCLM.contDiff.comp (contDiff_bend p q k)
  unfold tubeFun
  refine torusPoint.contDiff ?_ ?_ ?_ ?_
  · exact Real.contDiff_cos.comp (contDiff_const.sub him)
  · exact Real.contDiff_sin.comp (contDiff_const.sub him)
  · exact (contDiff_const.mul contDiff_fst).sub (contDiff_const.mul hre)
  · exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul hre)

/-- The disc coordinate has period `2π` in the circle variable. -/
theorem bend_add_two_pi (p q k : ℤ) (t : ℝ) (w : ℂ) :
    bend p q k (t + 2 * π, w) = bend p q k (t, w) := by
  unfold bend
  rw [SphereTube.twist_add_two_pi]
  rfl

/-- The tube has period `2π` in the circle variable. -/
theorem tubeFun_add_two_pi (p q k : ℤ) (t : ℝ) (w : ℂ) :
    tubeFun p q k (t + 2 * π, w) = tubeFun p q k (t, w) := by
  unfold tubeFun
  rw [bend_add_two_pi]
  simp only
  rw [← torusPoint.add_int_mul_two_pi _ _ (q * t - p * (bend p q k (t, w)).re)
    (p * t + q * (bend p q k (t, w)).re) q p]
  congr 1 <;> ring

/-- The disc coordinate of a point of the core vanishes. -/
theorem bend_zero (p q k : ℤ) (t : ℝ) : bend p q k (t, 0) = 0 := by
  unfold bend SphereTube.twist
  simp

/-- The core of the tube is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`. -/
theorem tubeFun_zero (p q k : ℤ) (t : ℝ) :
    tubeFun p q k (t, 0) = torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  unfold tubeFun
  rw [bend_zero]
  simp only [Complex.zero_im, Complex.zero_re, sub_zero, mul_zero, add_zero]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h3 : (√2 : ℝ) / 2 = 1 / √2 := by
    rw [div_eq_div_iff (by norm_num) h2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, h3]

/-- A point `w` of the plane is determined by `w / √(1 + |w|²)`. -/
theorem eq_of_div_rho_eq {x y : ℝ × ℂ}
    (h : ((SphereTube.rho x)⁻¹ : ℝ) • x.2 = ((SphereTube.rho y)⁻¹ : ℝ) • y.2) : x.2 = y.2 := by
  have hx := SphereTube.rho_pos x
  have hy := SphereTube.rho_pos y
  have hn : (SphereTube.rho x)⁻¹ * ‖x.2‖ = (SphereTube.rho y)⁻¹ * ‖y.2‖ := by
    have := congrArg norm h
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx),
      abs_of_pos (inv_pos.2 hy)] at this
  have hsq : ‖x.2‖ ^ 2 * SphereTube.rho y ^ 2 = ‖y.2‖ ^ 2 * SphereTube.rho x ^ 2 := by
    have h1 : ‖x.2‖ * SphereTube.rho y = ‖y.2‖ * SphereTube.rho x := by
      field_simp at hn
      linarith
    calc ‖x.2‖ ^ 2 * SphereTube.rho y ^ 2 = (‖x.2‖ * SphereTube.rho y) ^ 2 := by ring
      _ = (‖y.2‖ * SphereTube.rho x) ^ 2 := by rw [h1]
      _ = ‖y.2‖ ^ 2 * SphereTube.rho x ^ 2 := by ring
  rw [SphereTube.rho_sq, SphereTube.rho_sq] at hsq
  have hnorm : ‖x.2‖ ^ 2 = ‖y.2‖ ^ 2 := by linarith
  have hrho : SphereTube.rho x = SphereTube.rho y := by
    unfold SphereTube.rho
    rw [hnorm]
  rw [hrho] at h
  exact smul_right_injective ℂ (inv_pos.2 hy).ne' h

/-- Two points of `ℝ × ℂ` with the same image under the tube of `T(p, q)`, `p` and `q` coprime,
have the same disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem tubeFun_injective {p q : ℤ} (hpq : IsCoprime p q) (k : ℤ) {x y : ℝ × ℂ}
    (h : tubeFun p q k x = tubeFun p q k y) :
    x.2 = y.2 ∧ ∃ m : ℤ, x.1 - y.1 = m * (2 * π) := by
  have hAx := angle_mem_Ioo p q k x
  have hAy := angle_mem_Ioo p q k y
  have hcx := cos_angle_pos p q k x
  have hcy := cos_angle_pos p q k y
  have hsx := sin_angle_pos p q k x
  -- the radii agree
  have hcos : cos (π / 4 - (bend p q k x).im) = cos (π / 4 - (bend p q k y).im) := by
    have h' := h
    unfold tubeFun at h'
    rw [euclidean_four_ext_iff] at h'
    obtain ⟨h0, h1, -, -⟩ := h'
    simp only [torusPoint.apply_zero, torusPoint.apply_one] at h0 h1
    have e1 := Real.cos_sq_add_sin_sq (q * x.1 - p * (bend p q k x).re)
    have e2 := Real.cos_sq_add_sin_sq (q * y.1 - p * (bend p q k y).re)
    have hsq : cos (π / 4 - (bend p q k x).im) ^ 2 = cos (π / 4 - (bend p q k y).im) ^ 2 := by
      calc cos (π / 4 - (bend p q k x).im) ^ 2
          = (cos (π / 4 - (bend p q k x).im) * cos (q * x.1 - p * (bend p q k x).re)) ^ 2 +
            (cos (π / 4 - (bend p q k x).im) * sin (q * x.1 - p * (bend p q k x).re)) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
        _ = (cos (π / 4 - (bend p q k y).im) * cos (q * y.1 - p * (bend p q k y).re)) ^ 2 +
            (cos (π / 4 - (bend p q k y).im) * sin (q * y.1 - p * (bend p q k y).re)) ^ 2 := by
            rw [h0, h1]
        _ = cos (π / 4 - (bend p q k y).im) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
    exact (sq_eq_sq₀ hcx.le hcy.le).1 hsq
  have hangle : π / 4 - (bend p q k x).im = π / 4 - (bend p q k y).im :=
    Real.injOn_cos ⟨hAx.1.le, by linarith [hAx.2, Real.pi_pos]⟩
      ⟨hAy.1.le, by linarith [hAy.2, Real.pi_pos]⟩ hcos
  have him : (bend p q k x).im = (bend p q k y).im := by linarith
  -- the angles agree modulo `2π`
  have h' := h
  unfold tubeFun at h'
  rw [← hangle, torusPoint.eq_iff] at h'
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ : (∃ m : ℤ, q * x.1 - p * (bend p q k x).re -
      (q * y.1 - p * (bend p q k y).re) = m * (2 * π)) ∧
      ∃ n : ℤ, p * x.1 + q * (bend p q k x).re - (p * y.1 + q * (bend p q k y).re) =
        n * (2 * π) :=
    ⟨h'.1.resolve_left hcx.ne', h'.2.resolve_left hsx.ne'⟩
  -- the displacements along the torus agree
  have hN : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    have hne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [hcon.1, hcon.2] at hpq
      exact not_isCoprime_zero_zero hpq
    rcases hne with h0 | h0
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      positivity
  have hkey : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * ((bend p q k x).re - (bend p q k y).re) =
      ((q * n - p * m : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linear_combination (q : ℝ) * hn - (p : ℝ) * hm
  have hz : q * n - p * m = 0 := by
    have hb1 := abs_lt.1 (abs_re_bend_lt p q k x)
    have hb2 := abs_lt.1 (abs_re_bend_lt p q k y)
    have he := eps_mul_lt_half p q
    have hep := eps_pos p q
    have habs : |((q * n - p * m : ℤ) : ℝ)| < 1 := by
      have h1 : |((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * ((bend p q k x).re - (bend p q k y).re)| < 1 := by
        rw [abs_mul, abs_of_pos hN]
        have h2 : |(bend p q k x).re - (bend p q k y).re| < 2 * eps p q := by
          rw [abs_lt]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
        nlinarith [abs_nonneg ((bend p q k x).re - (bend p q k y).re)]
      rw [hkey, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
      by_contra hge
      rw [not_lt] at hge
      nlinarith [Real.two_le_pi]
    have : |q * n - p * m| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.1 this
  have hre : (bend p q k x).re = (bend p q k y).re := by
    rw [hz, Int.cast_zero, zero_mul] at hkey
    have : (bend p q k x).re - (bend p q k y).re = 0 :=
      (mul_eq_zero.1 hkey).resolve_left hN.ne'
    linarith
  -- the circle coordinates agree modulo `2π`
  obtain ⟨j, hj⟩ : ∃ j : ℤ, x.1 - y.1 = j * (2 * π) := by
    refine exists_int_mul_two_pi_of_isCoprime hpq.symm ⟨m, ?_⟩ ⟨n, ?_⟩
    · rw [← hm, hre]; ring
    · rw [← hn, hre]; ring
  refine ⟨?_, j, hj⟩
  -- the disc coordinates agree
  have hbend : bend p q k x = bend p q k y := Complex.ext hre him
  have hexp : Complex.exp ((k : ℂ) * (x.1 : ℂ) * Complex.I)
      = Complex.exp ((k : ℂ) * (y.1 : ℂ) * Complex.I) := by
    have : (k : ℂ) * (x.1 : ℂ) * Complex.I = (k : ℂ) * (y.1 : ℂ) * Complex.I
        + ((k * j : ℤ) : ℂ) * (2 * π * Complex.I) := by
      have : x.1 = y.1 + j * (2 * π) := by linarith
      rw [this]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold bend SphereTube.twist at hbend
  rw [hexp] at hbend
  apply eq_of_div_rho_eq
  have hepc : ((eps p q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (eps_pos p q).ne'
  have hE : Complex.exp ((k : ℂ) * (y.1 : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.real_smul, Complex.real_smul]
  apply mul_left_cancel₀ (mul_ne_zero hepc hE)
  push_cast at hbend ⊢
  linear_combination hbend

/-- The derivative of a curve of polar points whose radii and angles all move: the radial part
plus the angular part. -/
theorem hasDerivAt_torusPoint {r₁ r₂ f g : ℝ → ℝ} {r₁' r₂' f' g' t : ℝ}
    (h₁ : HasDerivAt r₁ r₁' t) (h₂ : HasDerivAt r₂ r₂' t) (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => torusPoint (r₁ s) (r₂ s) (f s) (g s))
      (torusPoint r₁' r₂' (f t) (g t) +
        torusPoint (r₁ t * f') (r₂ t * g') (f t + π / 2) (g t + π / 2)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun s => r₁ s * cos (f s))
      (r₁' * cos (f t) + r₁ t * f' * cos (f t + π / 2)) t
    rw [cos_add_pi_div_two]
    exact (h₁.mul hf.cos).congr_deriv (by ring)
  · show HasDerivAt (fun s => r₁ s * sin (f s))
      (r₁' * sin (f t) + r₁ t * f' * sin (f t + π / 2)) t
    rw [sin_add_pi_div_two]
    exact (h₁.mul hf.sin).congr_deriv (by ring)
  · show HasDerivAt (fun s => r₂ s * cos (g s))
      (r₂' * cos (g t) + r₂ t * g' * cos (g t + π / 2)) t
    rw [cos_add_pi_div_two]
    exact (h₂.mul hg.cos).congr_deriv (by ring)
  · show HasDerivAt (fun s => r₂ s * sin (g s))
      (r₂' * sin (g t) + r₂ t * g' * sin (g t + π / 2)) t
    rw [sin_add_pi_div_two]
    exact (h₂.mul hg.sin).congr_deriv (by ring)

/-- The coordinates of the sphere near the Clifford torus, read on `ℝ × ℂ`: the point
`(t, c + i s)` goes to `(cos (π/4 - s) e^{i(qt - pc)}, sin (π/4 - s) e^{i(pt + qc)})`, which is
reached from the point of parameter `t` of the torus knot `T(p, q)` by moving by `c` along the
Clifford torus and by `s` across it. -/
def polar (p q : ℤ) (y : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (cos (π / 4 - y.2.im)) (sin (π / 4 - y.2.im)) (q * y.1 - p * y.2.re)
    (p * y.1 + q * y.2.re)

/-- The tube is the composition of the disc coordinate with the coordinates of the sphere near
the Clifford torus. -/
theorem tubeFun_eq_polar (p q k : ℤ) (x : ℝ × ℂ) :
    tubeFun p q k x = polar p q (x.1, bend p q k x) := rfl

/-- The coordinates of the sphere near the Clifford torus are smooth. -/
theorem contDiff_polar (p q : ℤ) : ContDiff ℝ ∞ (polar p q) := by
  have hre : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  unfold polar
  refine torusPoint.contDiff ?_ ?_ ?_ ?_
  · exact Real.contDiff_cos.comp (contDiff_const.sub him)
  · exact Real.contDiff_sin.comp (contDiff_const.sub him)
  · exact (contDiff_const.mul contDiff_fst).sub (contDiff_const.mul hre)
  · exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul hre)

/-- The velocity at time `0` of the image of the line `u ↦ y + u v` under the coordinates of the
sphere near the Clifford torus. -/
theorem hasDerivAt_polar_line (p q : ℤ) (y v : ℝ × ℂ) :
    HasDerivAt (fun u : ℝ => polar p q (y + u • v))
      (torusPoint (sin (π / 4 - y.2.im) * v.2.im) (-(cos (π / 4 - y.2.im) * v.2.im))
          (q * y.1 - p * y.2.re) (p * y.1 + q * y.2.re) +
        torusPoint (cos (π / 4 - y.2.im) * (q * v.1 - p * v.2.re))
          (sin (π / 4 - y.2.im) * (p * v.1 + q * v.2.re))
          (q * y.1 - p * y.2.re + π / 2) (p * y.1 + q * y.2.re + π / 2)) 0 := by
  have hA : HasDerivAt (fun u : ℝ => π / 4 - (y.2.im + u * v.2.im)) (-v.2.im) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add y.2.im
    simpa using h.const_sub (π / 4)
  have h₁ := hA.cos
  have h₂ := hA.sin
  have hf : HasDerivAt (fun u : ℝ => (q : ℝ) * (y.1 + u * v.1) - p * (y.2.re + u * v.2.re))
      (q * v.1 - p * v.2.re) 0 := by
    have e1 : HasDerivAt (fun u : ℝ => (q : ℝ) * (y.1 + u * v.1)) (q * v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add y.1).const_mul (q : ℝ)
    have e2 : HasDerivAt (fun u : ℝ => (p : ℝ) * (y.2.re + u * v.2.re)) (p * v.2.re) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add y.2.re).const_mul (p : ℝ)
    exact e1.sub e2
  have hg : HasDerivAt (fun u : ℝ => (p : ℝ) * (y.1 + u * v.1) + q * (y.2.re + u * v.2.re))
      (p * v.1 + q * v.2.re) 0 := by
    have e1 : HasDerivAt (fun u : ℝ => (p : ℝ) * (y.1 + u * v.1)) (p * v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add y.1).const_mul (p : ℝ)
    have e2 : HasDerivAt (fun u : ℝ => (q : ℝ) * (y.2.re + u * v.2.re)) (q * v.2.re) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add y.2.re).const_mul (q : ℝ)
    exact e1.add e2
  have h := hasDerivAt_torusPoint h₁ h₂ hf hg
  have efun : (fun u : ℝ => polar p q (y + u • v)) = fun u : ℝ =>
      torusPoint (cos (π / 4 - (y.2.im + u * v.2.im))) (sin (π / 4 - (y.2.im + u * v.2.im)))
        ((q : ℝ) * (y.1 + u * v.1) - p * (y.2.re + u * v.2.re))
        ((p : ℝ) * (y.1 + u * v.1) + q * (y.2.re + u * v.2.re)) := by
    funext u
    simp [polar]
  rw [efun]
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero, mul_neg, neg_mul, neg_neg]

/-- The differential of the coordinates of the sphere near the Clifford torus is injective where
both radii are positive, if `p` and `q` are not both zero. -/
theorem fderiv_polar_injective {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) {y : ℝ × ℂ}
    (hc : 0 < cos (π / 4 - y.2.im)) (hs : 0 < sin (π / 4 - y.2.im)) :
    Function.Injective (fderiv ℝ (polar p q) y) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd : HasFDerivAt (polar p q) (fderiv ℝ (polar p q) y) (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (((contDiff_polar p q).differentiable (by simp)) y).hasFDerivAt
  have hl : HasDerivAt (fun u : ℝ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h1 : HasDerivAt (polar p q ∘ fun u : ℝ => y + u • v) (fderiv ℝ (polar p q) y v) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) hl
  have h2 := (hasDerivAt_polar_line p q y v).unique h1
  rw [hv, euclidean_four_ext_iff] at h2
  obtain ⟨e0, e1, e2, e3⟩ := h2
  simp only [PiLp.add_apply, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, cos_add_pi_div_two, sin_add_pi_div_two, PiLp.zero_apply] at e0 e1 e2 e3
  set a := (q : ℝ) * y.1 - p * y.2.re
  set b := (p : ℝ) * y.1 + q * y.2.re
  have ha := Real.cos_sq_add_sin_sq a
  have hb := Real.cos_sq_add_sin_sq b
  have him : sin (π / 4 - y.2.im) * v.2.im = 0 := by
    linear_combination cos a * e0 + sin a * e1 - sin (π / 4 - y.2.im) * v.2.im * ha
  have hα : cos (π / 4 - y.2.im) * (q * v.1 - p * v.2.re) = 0 := by
    linear_combination cos a * e1 - sin a * e0 -
      cos (π / 4 - y.2.im) * (q * v.1 - p * v.2.re) * ha
  have hβ : sin (π / 4 - y.2.im) * (p * v.1 + q * v.2.re) = 0 := by
    linear_combination cos b * e3 - sin b * e2 -
      sin (π / 4 - y.2.im) * (p * v.1 + q * v.2.re) * hb
  have him' : v.2.im = 0 := (mul_eq_zero.1 him).resolve_left hs.ne'
  have hα' : (q : ℝ) * v.1 - p * v.2.re = 0 := (mul_eq_zero.1 hα).resolve_left hc.ne'
  have hβ' : (p : ℝ) * v.1 + q * v.2.re = 0 := (mul_eq_zero.1 hβ).resolve_left hs.ne'
  have hN : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by
    rcases hpq with h0 | h0
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      positivity
  have h1' : v.1 = 0 := by
    have : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * v.1 = 0 := by
      linear_combination (q : ℝ) * hα' + (p : ℝ) * hβ'
    exact (mul_eq_zero.1 this).resolve_left hN
  have hre' : v.2.re = 0 := by
    have : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * v.2.re = 0 := by
      linear_combination (q : ℝ) * hβ' - (p : ℝ) * hα'
    exact (mul_eq_zero.1 this).resolve_left hN
  exact Prod.ext h1' (Complex.ext hre' him')

/-- A left inverse of the map `(t, w) ↦ (t, c + i s)`: it sends `(t, ζ)` to
`(t, e^{-ikt} (ζ/ε) / √(1 - |ζ/ε|²))`. -/
def unbend (p q k : ℤ) (y : ℝ × ℂ) : ℝ × ℂ :=
  (y.1, ((sqrt (1 - ‖y.2‖ ^ 2 / eps p q ^ 2))⁻¹ / eps p q : ℝ) •
    (Complex.exp (-((k : ℂ) * y.1 * Complex.I)) * y.2))

/-- The map `unbend` undoes the disc coordinate. -/
theorem unbend_bend (p q k : ℤ) (x : ℝ × ℂ) : unbend p q k (x.1, bend p q k x) = x := by
  have hρ := SphereTube.rho_pos x
  have hε := eps_pos p q
  have h1 : 1 - ‖bend p q k x‖ ^ 2 / eps p q ^ 2 = ((SphereTube.rho x)⁻¹) ^ 2 := by
    rw [norm_bend]
    have := SphereTube.rho_sq x
    field_simp
    linarith
  have h2 : (sqrt (1 - ‖bend p q k x‖ ^ 2 / eps p q ^ 2))⁻¹ = SphereTube.rho x := by
    rw [h1, Real.sqrt_sq (inv_pos.2 hρ).le, inv_inv]
  unfold unbend
  refine Prod.ext rfl ?_
  simp only
  rw [h2]
  unfold bend SphereTube.twist
  rw [Complex.real_smul, ← mul_assoc, ← mul_assoc]
  have hρc : ((SphereTube.rho x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hεc : ((eps p q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hexp : Complex.exp (-((k : ℂ) * (x.1 : ℂ) * Complex.I)) *
      Complex.exp ((k : ℂ) * (x.1 : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  push_cast
  field_simp
  linear_combination x.2 * hexp

/-- The map `unbend` is differentiable on the open disc of radius `ε`. -/
theorem differentiableAt_unbend (p q k : ℤ) {y : ℝ × ℂ} (hy : ‖y.2‖ < eps p q) :
    DifferentiableAt ℝ (unbend p q k) y := by
  have hε := eps_pos p q
  have hpos : 0 < 1 - ‖y.2‖ ^ 2 / eps p q ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hy (norm_nonneg _) (by norm_num)
  have hsnd : DifferentiableAt ℝ (fun y : ℝ × ℂ => y.2) y := differentiableAt_snd
  have hfst : DifferentiableAt ℝ (fun y : ℝ × ℂ => y.1) y := differentiableAt_fst
  have hns : DifferentiableAt ℝ (fun y : ℝ × ℂ => ‖y.2‖ ^ 2) y := hsnd.norm_sq ℝ
  have hn : DifferentiableAt ℝ (fun y : ℝ × ℂ => 1 - ‖y.2‖ ^ 2 / eps p q ^ 2) y := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const _).sub (hns.mul_const _)
  have hsq : DifferentiableAt ℝ (fun y : ℝ × ℂ => sqrt (1 - ‖y.2‖ ^ 2 / eps p q ^ 2)) y :=
    hn.sqrt hpos.ne'
  have hinv : DifferentiableAt ℝ
      (fun y : ℝ × ℂ => (sqrt (1 - ‖y.2‖ ^ 2 / eps p q ^ 2))⁻¹ / eps p q) y := by
    simp only [div_eq_mul_inv (a := (sqrt _)⁻¹)]
    exact (hsq.fun_inv (Real.sqrt_pos.2 hpos).ne').mul_const _
  have harg : DifferentiableAt ℝ (fun y : ℝ × ℂ => -((k : ℂ) * (y.1 : ℂ) * Complex.I)) y :=
    (((differentiableAt_const _).mul
      (Complex.ofRealCLM.differentiableAt.comp y hfst)).mul_const _).neg
  have hexp : DifferentiableAt ℝ
      (fun y : ℝ × ℂ => Complex.exp (-((k : ℂ) * (y.1 : ℂ) * Complex.I)) * y.2) y :=
    harg.cexp.mul hsnd
  exact hfst.prodMk (hinv.smul hexp)

/-- A differentiable map with a differentiable left inverse has injective differential. -/
theorem fderiv_injective_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {h : F → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x)) (hhg : ∀ y, h (g y) = y) :
    Function.Injective (fderiv ℝ g x) := by
  have hcomp : h ∘ g = id := funext hhg
  have hchain : fderiv ℝ (h ∘ g) x = (fderiv ℝ h (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x hh hg
  rw [hcomp, fderiv_id] at hchain
  intro v₁ v₂ hv
  have := congrArg (fun φ : E →L[ℝ] E => φ v₁ - φ v₂) hchain
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hv, sub_self] at this
  exact sub_eq_zero.1 this

/-- The differential of the tube of `T(p, q)`, as a map into `ℝ⁴`, is injective at every point,
if `p` and `q` are not both zero. -/
theorem fderiv_tubeFun_injective {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (k : ℤ) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (tubeFun p q k) x) := by
  have hG : DifferentiableAt ℝ (fun x : ℝ × ℂ => (x.1, bend p q k x)) x :=
    differentiableAt_fst.prodMk (((contDiff_bend p q k).differentiable (by simp)) x)
  have hP : DifferentiableAt ℝ (polar p q) (x.1, bend p q k x) :=
    ((contDiff_polar p q).differentiable (by simp)) _
  have hchain : fderiv ℝ (polar p q ∘ fun x : ℝ × ℂ => (x.1, bend p q k x)) x =
      (fderiv ℝ (polar p q) (x.1, bend p q k x)).comp
        (fderiv ℝ (fun x : ℝ × ℂ => (x.1, bend p q k x)) x) :=
    fderiv_comp x hP hG
  have h1 : Function.Injective (fderiv ℝ (polar p q) (x.1, bend p q k x)) :=
    fderiv_polar_injective (y := (x.1, bend p q k x)) hpq (cos_angle_pos p q k x)
      (sin_angle_pos p q k x)
  have h2 : Function.Injective (fderiv ℝ (fun x : ℝ × ℂ => (x.1, bend p q k x)) x) :=
    fderiv_injective_of_leftInverse hG
      (differentiableAt_unbend p q k (norm_bend_lt p q k x)) (unbend_bend p q k)
  have hfun : tubeFun p q k = polar p q ∘ fun x : ℝ × ℂ => (x.1, bend p q k x) := rfl
  rw [hfun, hchain, ContinuousLinearMap.coe_comp]
  exact h1.comp h2

/-- The point of `ℝ⁴` at the parameter `t` of the torus knot `T(p, q)`:
`(e^{iqt}, e^{ipt}) / √2`. -/
theorem coe_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (i : Fin 1) (t : ℝ) :
    ((torusKnot p q h i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      = torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
  show torusCurve p q 0 t = _
  unfold torusCurve
  rw [h]
  simp

/-- The tube of the torus knot `T(p, q)` twisted `k` times, as a map into the 3-sphere. -/
def tubeMap (p q k : ℤ) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict (tubeFun p q k) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (tubeFun_mem_sphere p q k)

/-- The point of `ℝ⁴` underlying a point of the tube. -/
theorem coe_tubeMap (p q k : ℤ) (x : ℝ × ℂ) :
    ((tubeMap p q k x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      = tubeFun p q k x := rfl

/-- Coprime integers are not both zero. -/
theorem ne_zero_or_ne_zero_of_gcd_eq_one {p q : ℤ} (h : Int.gcd p q = 1) : p ≠ 0 ∨ q ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  rw [hcon.1, hcon.2] at h
  simp at h

/-- The tube of the torus knot `T(p, q)` in the 3-sphere, twisted `k` times:
`(t, w) ↦ (cos (π/4 - s) e^{i(qt - pc)}, sin (π/4 - s) e^{i(pt + qc)})` with
`c + i s = ε e^{ikt} w / √(1 + |w|²)` and `ε = 1 / (2 (p² + q² + 1))`.  For `k = 0` the parallel of
the tube is a push-off of the knot inside the Clifford torus. -/
def tube (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) : Tube (torusKnot p q h) where
  toFun _ := tubeMap p q k
  contMDiff' _ :=
    SphereTube.contMDiff_codRestrict (contDiff_tubeFun p q k) (tubeFun_mem_sphere p q k)
  periodic' _ t w := Subtype.ext (tubeFun_add_two_pi p q k t w)
  mfderiv_injective' _ x :=
    SphereTube.mfderiv_codRestrict_injective (contDiff_tubeFun p q k) (tubeFun_mem_sphere p q k) x
      (fderiv_tubeFun_injective (ne_zero_or_ne_zero_of_gcd_eq_one h) k x)
  injective' _ _ _ _ _ _ hh :=
    ⟨Subsingleton.elim _ _,
      tubeFun_injective (Int.isCoprime_iff_gcd_eq_one.2 h) k (congrArg Subtype.val hh)⟩
  core' i t := Subtype.ext (by rw [coe_tubeMap, tubeFun_zero, coe_torusKnot])

/-- The point of `ℝ⁴` underlying a point of the tube of the torus knot. -/
theorem coe_tube (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) (i : Fin 1) (x : ℝ × ℂ) :
    ((tube p q h k i x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      = tubeFun p q k x := rfl

/-- The derivative of a differentiable map in the direction `v` is the velocity at time `0` of
the image of the line `s ↦ x + s v`. -/
theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (v : E) : HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  have hl : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact hd.comp_hasDerivAt (0 : ℝ) hl

/-- The tube is differentiable. -/
theorem differentiableAt_tubeFun (p q k : ℤ) (x : ℝ × ℂ) :
    DifferentiableAt ℝ (tubeFun p q k) x :=
  ((contDiff_tubeFun p q k).differentiable (by simp)) x

/-- The disc coordinate along the line through the origin in the direction `b` of the disc has
velocity `ε b`. -/
theorem hasDerivAt_bend_line (p q k : ℤ) (b : ℂ) :
    HasDerivAt (fun s : ℝ => bend p q k (0, s • b)) (eps p q • b) 0 := by
  have hρ : DifferentiableAt ℝ (fun s : ℝ => eps p q / SphereTube.rho ((0 : ℝ), s • b)) 0 := by
    have h1 : DifferentiableAt ℝ (fun s : ℝ => SphereTube.rho ((0 : ℝ), s • b)) 0 := by
      have h2 : DifferentiableAt ℝ SphereTube.rho ((0 : ℝ), (0 : ℝ) • b) :=
        (SphereTube.contDiff_rho.differentiable (by simp)) _
      have h3 : DifferentiableAt ℝ (fun s : ℝ => ((0 : ℝ), s • b)) 0 :=
        (differentiableAt_const _).prodMk (differentiableAt_id.smul_const b)
      exact DifferentiableAt.comp (g := SphereTube.rho) (f := fun s : ℝ => ((0 : ℝ), s • b))
        (0 : ℝ) h2 h3
    exact (differentiableAt_const _).div h1 (SphereTube.rho_pos _).ne'
  have hs : HasDerivAt (fun s : ℝ => s • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
  have h := hρ.hasDerivAt.smul hs
  have hfun : (fun s : ℝ => bend p q k (0, s • b)) =
      fun s : ℝ => (eps p q / SphereTube.rho ((0 : ℝ), s • b)) • (s • b) := by
    funext s
    unfold bend SphereTube.twist
    simp
  rw [hfun]
  refine h.congr_deriv ?_
  have hρ0 : SphereTube.rho ((0 : ℝ), (0 : ℝ) • b) = 1 := by
    unfold SphereTube.rho
    simp
  rw [hρ0]
  simp

end Knot.TorusKnotTube

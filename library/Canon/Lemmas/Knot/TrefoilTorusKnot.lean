/-
The trefoil knot of Euclidean space is a torus knot of the 3-sphere: an explicit isotopy.
-/
import Canon.Knot.Torus
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# The trefoils are the torus knots `T(∓3, 2)`

The trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of `ℝ³`, seen in the
3-sphere through the inverse stereographic projection, is isotopic to the torus knot
`Knot.torusKnot (-3) 2`, and its mirror image is isotopic to `Knot.torusKnot 3 2`.  This ties the
handedness convention of `Knot.torusKnot` to the curves of `ℝ³`: the left-handed trefoil is
`T(-3, 2)` and the right-handed trefoil is `T(3, 2)`, so that torus knots with two positive
parameters are the right-handed ones.

## Main results

* `Knot.TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot`: the left-handed trefoil is
  `T(-3, 2)`.
* `Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot`: the right-handed trefoil is
  `T(3, 2)`.

The isotopy has two stages, described here for the left-handed trefoil; a sign `ε = ±1` in front
of the third coordinate of `ℝ³` covers both trefoils at once.

* In `ℝ³` the core radius of the torus of revolution carrying the trefoil is decreased from `2` to
  `√2`.  The torus of revolution with core radius `√2` and tube radius `1` is the image of the
  Clifford torus under the stereographic projection.
* On the Clifford torus the curve is `t ↦ (e^{2it}, i e^{-iE(3t)}) / √2`, where `E` is the circle
  map with `cos E = (1 + √2 cos ν) / (√2 + cos ν)` and `sin E = sin ν / (√2 + cos ν)`.  The maps
  `cos E = (b + a cos ν) / (a + b cos ν)`, `sin E = sin ν / (a + b cos ν)` with `a² = 1 + b²`
  join it to the identity (`b = 0`), and a rotation of the second coordinate removes the
  factor `i`.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace TrefoilTorus

/-! ### The circle maps -/

/-- The number `a = √(1 + (1 - u)²)`, so that `a² = 1 + b²` for `b = 1 - u`. -/
def kepA (u : ℝ) : ℝ := √(1 + (1 - u) ^ 2)

/-- The denominator `a + b cos ν` of the circle map, with `b = 1 - u` and `a = √(1 + b²)`. -/
def kepD (u ν : ℝ) : ℝ := kepA u + (1 - u) * cos ν

/-- The cosine `(b + a cos ν) / (a + b cos ν)` of the image of the angle `ν` under the circle map
with parameter `u`, where `b = 1 - u` and `a = √(1 + b²)`. -/
def kepC (u ν : ℝ) : ℝ := ((1 - u) + kepA u * cos ν) / kepD u ν

/-- The sine `sin ν / (a + b cos ν)` of the image of the angle `ν` under the circle map with
parameter `u`, where `b = 1 - u` and `a = √(1 + b²)`. -/
def kepS (u ν : ℝ) : ℝ := sin ν / kepD u ν

theorem kepA_sq (u : ℝ) : kepA u ^ 2 = 1 + (1 - u) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem kepA_pos (u : ℝ) : 0 < kepA u :=
  Real.sqrt_pos.2 (by positivity)

/-- The denominator of the circle map is positive. -/
theorem kepD_pos (u ν : ℝ) : 0 < kepD u ν := by
  unfold kepD
  by_contra h
  rw [not_lt] at h
  have ha := kepA_pos u
  have hA := kepA_sq u
  have h1 : kepA u ≤ -((1 - u) * cos ν) := by linarith
  have h2 : kepA u * kepA u ≤ (-((1 - u) * cos ν)) * (-((1 - u) * cos ν)) :=
    mul_le_mul h1 h1 ha.le (by linarith)
  have h3 : 0 ≤ (1 - u) ^ 2 * (1 - cos ν ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (cos_sq_le_one ν))
  nlinarith

/-- The circle map takes values on the unit circle. -/
theorem kepC_sq_add_kepS_sq (u ν : ℝ) : kepC u ν ^ 2 + kepS u ν ^ 2 = 1 := by
  have hD := (kepD_pos u ν).ne'
  have hA := kepA_sq u
  have hsc := sin_sq_add_cos_sq ν
  unfold kepC kepS
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD)]
  unfold kepD
  linear_combination (cos ν ^ 2 - 1) * hA + hsc

/-- The circle map has period `2π` in the angle. -/
theorem kepC_add_int_mul_two_pi (u ν : ℝ) (n : ℤ) : kepC u (ν + n * (2 * π)) = kepC u ν := by
  simp only [kepC, kepD, cos_add_int_mul_two_pi]

theorem kepS_add_int_mul_two_pi (u ν : ℝ) (n : ℤ) : kepS u (ν + n * (2 * π)) = kepS u ν := by
  simp only [kepS, kepD, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The circle map sends two opposite angles to different points. -/
theorem kep_add_pi_ne (u ν : ℝ) :
    ¬ (kepC u (ν + π) = kepC u ν ∧ kepS u (ν + π) = kepS u ν) := by
  rintro ⟨hC, hS⟩
  have hD := kepD_pos u ν
  have hD' := kepD_pos u (ν + π)
  have ha := kepA_pos u
  have hA := kepA_sq u
  have hsc := sin_sq_add_cos_sq ν
  unfold kepC at hC
  unfold kepS at hS
  rw [div_eq_div_iff hD'.ne' hD.ne'] at hC hS
  unfold kepD at hC hS hD hD'
  rw [cos_add_pi] at hC hS hD'
  rw [sin_add_pi] at hS
  have hs : sin ν = 0 := by
    have : sin ν * (2 * kepA u) = 0 := by linear_combination (-1 : ℝ) * hS
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hc : cos ν = 0 := by
    have : cos ν * (2 * (kepA u ^ 2 - (1 - u) ^ 2)) = 0 := by linear_combination (-1 : ℝ) * hC
    rw [hA] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [hs, hc] at hsc
  norm_num at hsc

theorem kepA_zero : kepA 0 = √2 := by
  unfold kepA
  norm_num

theorem kepA_one : kepA 1 = 1 := by
  unfold kepA
  norm_num

theorem kepC_one (ν : ℝ) : kepC 1 ν = cos ν := by
  simp [kepC, kepD, kepA_one]

theorem kepS_one (ν : ℝ) : kepS 1 ν = sin ν := by
  simp [kepS, kepD, kepA_one]

theorem contDiff_kepA : ContDiff ℝ ∞ kepA := by
  unfold kepA
  refine ContDiff.sqrt (by fun_prop) fun u => ?_
  positivity

/-- The circle maps depend smoothly on the parameter and the angle. -/
theorem contDiff_kepC {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p => kepC (f p) (g p) := by
  unfold kepC kepD
  have hA : ContDiff ℝ ∞ fun p => kepA (f p) := contDiff_kepA.comp hf
  have hc : ContDiff ℝ ∞ fun p => cos (g p) := contDiff_cos.comp hg
  refine ContDiff.div ((contDiff_const.sub hf).add (hA.mul hc))
    (hA.add ((contDiff_const.sub hf).mul hc)) fun p => ?_
  exact (kepD_pos (f p) (g p)).ne'

theorem contDiff_kepS {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p => kepS (f p) (g p) := by
  unfold kepS kepD
  have hA : ContDiff ℝ ∞ fun p => kepA (f p) := contDiff_kepA.comp hf
  have hc : ContDiff ℝ ∞ fun p => cos (g p) := contDiff_cos.comp hg
  refine ContDiff.div (contDiff_sin.comp hg)
    (hA.add ((contDiff_const.sub hf).mul hc)) fun p => ?_
  exact (kepD_pos (f p) (g p)).ne'

/-! ### The family of curves on the Clifford torus -/

/-- The curve `t ↦ (e^{2it}, e^{i(1 - u)π/2} e^{-iεE_u(3t)}) / √2` on the Clifford torus, where
`E_u` is the circle map with parameter `u` and `ε` is a sign.  For `u = 0` it is the image under
the inverse stereographic projection of the trefoil with core radius `√2` (`ε = 1`) or of its
mirror image (`ε = -1`); for `u = 1` it is the torus knot `T(-3ε, 2)`. -/
def family (ε u t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[1 / √2 * cos (2 * t), 1 / √2 * sin (2 * t),
    1 / √2 * (kepC u (3 * t) * cos ((1 - u) * (π / 2))
      + ε * kepS u (3 * t) * sin ((1 - u) * (π / 2))),
    1 / √2 * (kepC u (3 * t) * sin ((1 - u) * (π / 2))
      - ε * kepS u (3 * t) * cos ((1 - u) * (π / 2)))]

theorem family_apply_zero (ε u t : ℝ) : family ε u t 0 = 1 / √2 * cos (2 * t) := rfl

theorem family_apply_one (ε u t : ℝ) : family ε u t 1 = 1 / √2 * sin (2 * t) := rfl

theorem family_apply_two (ε u t : ℝ) : family ε u t 2 =
    1 / √2 * (kepC u (3 * t) * cos ((1 - u) * (π / 2))
      + ε * kepS u (3 * t) * sin ((1 - u) * (π / 2))) := rfl

theorem family_apply_three (ε u t : ℝ) : family ε u t 3 =
    1 / √2 * (kepC u (3 * t) * sin ((1 - u) * (π / 2))
      - ε * kepS u (3 * t) * cos ((1 - u) * (π / 2))) := rfl

/-- The family is smooth in the parameter and the time. -/
theorem contDiff_family_comp (ε : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => family ε (f x) (g x) := by
  have h2 : ContDiff ℝ ∞ fun x => 2 * g x := contDiff_const.mul hg
  have h3 : ContDiff ℝ ∞ fun x => 3 * g x := contDiff_const.mul hg
  have hφ : ContDiff ℝ ∞ fun x => (1 - f x) * (π / 2) :=
    (contDiff_const.sub hf).mul contDiff_const
  have hC : ContDiff ℝ ∞ fun x => kepC (f x) (3 * g x) := contDiff_kepC hf h3
  have hS : ContDiff ℝ ∞ fun x => ε * kepS (f x) (3 * g x) :=
    contDiff_const.mul (contDiff_kepS hf h3)
  have hc : ContDiff ℝ ∞ fun x => cos ((1 - f x) * (π / 2)) := contDiff_cos.comp hφ
  have hs : ContDiff ℝ ∞ fun x => sin ((1 - f x) * (π / 2)) := contDiff_sin.comp hφ
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_cos.comp h2)
  · exact contDiff_const.mul (contDiff_sin.comp h2)
  · exact contDiff_const.mul ((hC.mul hc).add (hS.mul hs))
  · exact contDiff_const.mul ((hC.mul hs).sub (hS.mul hc))

/-- The family is jointly smooth. -/
theorem contDiff_family (ε : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => family ε p.1 p.2 :=
  contDiff_family_comp ε contDiff_fst contDiff_snd

/-- Each curve of the family is smooth. -/
theorem contDiff_family_curve (ε u : ℝ) : ContDiff ℝ ∞ (family ε u) :=
  contDiff_family_comp ε contDiff_const contDiff_id

/-- The curves of the family lie on the unit sphere. -/
theorem family_mem_sphere {ε : ℝ} (hε : ε ^ 2 = 1) (u t : ℝ) :
    family ε u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hr : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 := sin_sq_add_cos_sq (2 * t)
  have hφ := sin_sq_add_cos_sq ((1 - u) * (π / 2))
  have hCS := kepC_sq_add_kepS_sq u (3 * t)
  have h : ‖family ε u t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_four, family_apply_zero, family_apply_one, family_apply_two,
      family_apply_three]
    linear_combination (1 / √2 : ℝ) ^ 2 * h2
      + (1 / √2 : ℝ) ^ 2 * (kepC u (3 * t) ^ 2 + ε ^ 2 * kepS u (3 * t) ^ 2) * hφ
      + (1 / √2 : ℝ) ^ 2 * hCS + 2 * hr + (1 / √2 : ℝ) ^ 2 * kepS u (3 * t) ^ 2 * hε
  have h0 := norm_nonneg (family ε u t)
  nlinarith

/-- The curves of the family have period `2π`. -/
theorem family_periodic (ε u : ℝ) : Function.Periodic (family ε u) (2 * π) := by
  intro t
  have h2 : 2 * (t + 2 * π) = 2 * t + ((2 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  have h3 : 3 * (t + 2 * π) = 3 * t + ((3 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  simp only [family, h2, h3, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
    kepC_add_int_mul_two_pi, kepS_add_int_mul_two_pi]

/-- The velocity of a curve of the family vanishes nowhere: already its first complex coordinate
`e^{2it} / √2` moves. -/
theorem deriv_family_ne_zero (ε u t : ℝ) : deriv (family ε u) t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (family ε u) t :=
    ((contDiff_family_curve ε u).differentiable (by simp)) t
  have h := hd.hasDerivAt
  rw [h0, hasDerivAt_euclidean_iff] at h
  have d0 : HasDerivAt (fun s => family ε u s 0) (1 / √2 * -(2 * sin (2 * t))) t :=
    (hasDerivAt_cos_mul 2 t).const_mul (1 / √2)
  have d1 : HasDerivAt (fun s => family ε u s 1) (1 / √2 * (2 * cos (2 * t))) t :=
    (hasDerivAt_sin_mul 2 t).const_mul (1 / √2)
  have u0 := d0.unique (h 0)
  have u1 := d1.unique (h 1)
  have hr : (1 / √2 : ℝ) ≠ 0 := by positivity
  have e0 : (0 : EuclideanSpace ℝ (Fin 4)) 0 = 0 := rfl
  have e1 : (0 : EuclideanSpace ℝ (Fin 4)) 1 = 0 := rfl
  rw [e0] at u0
  rw [e1] at u1
  have hs : sin (2 * t) = 0 := by
    rcases mul_eq_zero.1 u0 with h | h
    · exact absurd h hr
    · linarith
  have hc : cos (2 * t) = 0 := by
    rcases mul_eq_zero.1 u1 with h | h
    · exact absurd h hr
    · linarith
  have := sin_sq_add_cos_sq (2 * t)
  rw [hs, hc] at this
  norm_num at this

/-- Each curve of the family is injective modulo its period. -/
theorem family_injective {ε : ℝ} (hε : ε ^ 2 = 1) {u s t : ℝ}
    (h : family ε u s = family ε u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hr : (1 / √2 : ℝ) ≠ 0 := by positivity
  have h0 : family ε u s 0 = family ε u t 0 := by rw [h]
  have h1 : family ε u s 1 = family ε u t 1 := by rw [h]
  have h2 : family ε u s 2 = family ε u t 2 := by rw [h]
  have h3 : family ε u s 3 = family ε u t 3 := by rw [h]
  rw [family_apply_zero, family_apply_zero] at h0
  rw [family_apply_one, family_apply_one] at h1
  rw [family_apply_two, family_apply_two] at h2
  rw [family_apply_three, family_apply_three] at h3
  have hc := mul_left_cancel₀ hr h0
  have hs := mul_left_cancel₀ hr h1
  have e2 := mul_left_cancel₀ hr h2
  have e3 := mul_left_cancel₀ hr h3
  obtain ⟨m, hm⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  · refine ⟨j, ?_⟩
    push_cast at hm
    linarith
  · exfalso
    have hs3 : 3 * s = 3 * t + π + ((3 * j + 1 : ℤ) : ℝ) * (2 * π) := by
      push_cast at hm ⊢
      linarith
    rw [hs3, kepC_add_int_mul_two_pi, kepS_add_int_mul_two_pi] at e2 e3
    have hφ := sin_sq_add_cos_sq ((1 - u) * (π / 2))
    refine kep_add_pi_ne u (3 * t) ⟨?_, ?_⟩
    · linear_combination cos ((1 - u) * (π / 2)) * e2 + sin ((1 - u) * (π / 2)) * e3
        - (kepC u (3 * t + π) - kepC u (3 * t)) * hφ
    · linear_combination ε * sin ((1 - u) * (π / 2)) * e2 - ε * cos ((1 - u) * (π / 2)) * e3
        - ε ^ 2 * (kepS u (3 * t + π) - kepS u (3 * t)) * hφ
        - (kepS u (3 * t + π) - kepS u (3 * t)) * hε

/-! ### The two ends of the family -/

theorem one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- At `u = 0` the family is the image under the inverse stereographic projection of the point
`((√2 + cos 3t) cos 2t, (√2 + cos 3t) sin 2t, ε sin 3t)` of `ℝ³`. -/
theorem family_zero {ε : ℝ} (hε : ε ^ 2 = 1) (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (e0 : x 0 = (√2 + cos (3 * t)) * cos (2 * t)) (e1 : x 1 = (√2 + cos (3 * t)) * sin (2 * t))
    (e2 : x 2 = ε * sin (3 * t)) :
    family ε 0 t = (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have hpos : 0 < √2 + cos (3 * t) := by linarith [one_lt_sqrt_two, neg_one_le_cos (3 * t)]
  have hn : ‖x‖ ^ 2 + 1 = 2 * √2 * (√2 + cos (3 * t)) := by
    rw [norm_sq_eq_sum_three, e0, e1, e2]
    have h2 := sin_sq_add_cos_sq (2 * t)
    have h3 := sin_sq_add_cos_sq (3 * t)
    linear_combination (√2 + cos (3 * t)) ^ 2 * h2 + h3 - hs + sin (3 * t) ^ 2 * hε
  have hn' : ‖x‖ ^ 2 - 1 = 2 * √2 * (√2 + cos (3 * t)) - 2 := by linarith
  have hD : kepD 0 (3 * t) = √2 + cos (3 * t) := by
    simp [kepD, kepA_zero]
  rw [stereoInv_apply, hn, hn', euclidean_four_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 / √2 * cos (2 * t) = 2 * x 0 / (2 * √2 * (√2 + cos (3 * t)))
    rw [e0]
    generalize cos (3 * t) = c at hpos
    have hc := hpos.ne'
    field_simp
  · show 1 / √2 * sin (2 * t) = 2 * x 1 / (2 * √2 * (√2 + cos (3 * t)))
    rw [e1]
    generalize cos (3 * t) = c at hpos
    have hc := hpos.ne'
    field_simp
  · show 1 / √2 * (kepC 0 (3 * t) * cos ((1 - 0) * (π / 2))
        + ε * kepS 0 (3 * t) * sin ((1 - 0) * (π / 2)))
      = 2 * x 2 / (2 * √2 * (√2 + cos (3 * t)))
    rw [e2, sub_zero, one_mul, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one, kepS,
      hD]
    generalize cos (3 * t) = c at hpos
    have hc := hpos.ne'
    field_simp
  · show 1 / √2 * (kepC 0 (3 * t) * sin ((1 - 0) * (π / 2))
        - ε * kepS 0 (3 * t) * cos ((1 - 0) * (π / 2)))
      = (2 * √2 * (√2 + cos (3 * t)) - 2) / (2 * √2 * (√2 + cos (3 * t)))
    rw [sub_zero, one_mul, cos_pi_div_two, sin_pi_div_two, mul_zero, sub_zero, mul_one, kepC, hD,
      kepA_zero]
    generalize cos (3 * t) = c at hpos
    have hc := hpos.ne'
    field_simp
    linear_combination (-1 : ℝ) * hs

/-- At `u = 1` and for the sign `ε = 1` the family is the torus knot `T(-3, 2)`. -/
theorem family_one (t : ℝ) : family 1 1 t = torusCurve (-3) 2 0 t := by
  have hg : Int.gcd (-3) 2 = 1 := by decide
  have h3 : ((-3 : ℤ) : ℝ) * t = -(3 * t) := by push_cast; ring
  rw [euclidean_four_ext_iff]
  unfold torusCurve
  rw [hg]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, family_apply_zero, family_apply_one, family_apply_two,
    family_apply_three, kepC_one, kepS_one]
  norm_num [h3]

/-- At `u = 1` and for the sign `ε = -1` the family is the torus knot `T(3, 2)`. -/
theorem family_neg_one (t : ℝ) : family (-1) 1 t = torusCurve 3 2 0 t := by
  have hg : Int.gcd 3 2 = 1 := by decide
  rw [euclidean_four_ext_iff]
  unfold torusCurve
  rw [hg]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, family_apply_zero, family_apply_one, family_apply_two,
    family_apply_three, kepC_one, kepS_one]
  norm_num

/-! ### The isotopies -/

/-- The trefoil with core radius `√2`, a knot in `ℝ³`: the curve
`t ↦ ((√2 + cos 3t) cos 2t, (√2 + cos 3t) sin 2t, sin 3t)`.  Its image in the 3-sphere lies on the
Clifford torus. -/
def cliffordTrefoil : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => trefoilFamily √2) (fun _ => contDiff_trefoilFamily √2)
    (fun _ => periodic_trefoilFamily √2) (fun _ => deriv_trefoilFamily_ne_zero one_lt_sqrt_two)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, trefoilFamily_injective one_lt_sqrt_two h⟩)

/-- In `ℝ³`, the left-handed trefoil is isotopic to the trefoil with core radius `√2`: the core
radius decreases from `2` to `√2`. -/
theorem leftTrefoil_isotopic_cliffordTrefoil : leftTrefoil.IsotopicB cliffordTrefoil := by
  have hu : ∀ v ∈ Set.Icc (0 : ℝ) 1, 1 < 2 - v * (2 - √2) := by
    intro v hv
    have h1 := one_lt_sqrt_two
    have h2 : √2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith [hv.1, hv.2]
  refine Link.isotopic_of_curveFamily _ _ (fun v _ t => trefoilFamily (2 - v * (2 - √2)) t)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 - p.1 * (2 - √2), p.2) :=
      (contDiff_const.sub (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    exact contDiff_trefoilFamily_uncurry.comp h
  · intro v _ _
    exact periodic_trefoilFamily _
  · intro v hv _ t
    exact deriv_trefoilFamily_ne_zero (hu v hv) t
  · intro v hv i j s t h
    exact ⟨Subsingleton.elim i j, trefoilFamily_injective (hu v hv) h⟩
  · intro i t
    show trefoilFamily (2 - 0 * (2 - √2)) t = trefoilCurve t
    rw [zero_mul, sub_zero, trefoilFamily_two]
  · intro i t
    show trefoilFamily (2 - 1 * (2 - √2)) t = trefoilFamily √2 t
    rw [one_mul, sub_sub_cancel]

/-- In `ℝ³`, the right-handed trefoil is isotopic to the mirror image of the trefoil with core
radius `√2`. -/
theorem rightTrefoil_isotopic_cliffordTrefoil_mirror :
    rightTrefoil.IsotopicB cliffordTrefoil.mirror :=
  leftTrefoil_isotopic_cliffordTrefoil.map _ _ _ _

/-- In the 3-sphere, the trefoil with core radius `√2` is isotopic to the torus knot
`T(-3, 2)`. -/
theorem cliffordTrefoil_toSphere_isotopic_torusKnot (h : Int.gcd (-3) 2 = 1) :
    cliffordTrefoil.toSphere.IsotopicB (torusKnot (-3) 2 h) := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  refine Link.isotopic_of_sphereCurveFamily _ _ (fun u _ t => family 1 u t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    exact contDiff_family 1
  · intro u _ _ t
    exact family_mem_sphere hε u t
  · intro u _ _
    exact family_periodic 1 u
  · intro u _ _ t
    exact deriv_family_ne_zero 1 u t
  · intro u _ i j s t h
    exact ⟨Subsingleton.elim i j, family_injective hε h⟩
  · intro i t
    exact family_zero hε t rfl rfl (one_mul _).symm
  · intro i t
    exact family_one t

/-- In the 3-sphere, the mirror image of the trefoil with core radius `√2` is isotopic to the
torus knot `T(3, 2)`. -/
theorem cliffordTrefoil_mirror_toSphere_isotopic_torusKnot (h : Int.gcd 3 2 = 1) :
    cliffordTrefoil.mirror.toSphere.IsotopicB (torusKnot 3 2 h) := by
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine Link.isotopic_of_sphereCurveFamily _ _ (fun u _ t => family (-1) u t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    exact contDiff_family (-1)
  · intro u _ _ t
    exact family_mem_sphere hε u t
  · intro u _ _
    exact family_periodic (-1) u
  · intro u _ _ t
    exact deriv_family_ne_zero (-1) u t
  · intro u _ i j s t h
    exact ⟨Subsingleton.elim i j, family_injective hε h⟩
  · intro i t
    refine family_zero hε t (x := mirrorMap (trefoilFamily √2 t)) rfl rfl ?_
    show -(trefoilFamily √2 t 2) = -1 * sin (3 * t)
    rw [neg_one_mul]
    rfl
  · intro i t
    exact family_neg_one t

/-- **The left-handed trefoil is the torus knot `T(-3, 2)`.**  The knot
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` of `ℝ³`, seen in the 3-sphere through the
inverse stereographic projection, is isotopic to the torus knot with parameters `(-3, 2)`. -/
theorem leftTrefoil_toSphere_isotopic_torusKnot (h : Int.gcd (-3) 2 = 1) :
    leftTrefoil.toSphere.IsotopicB (torusKnot (-3) 2 h) :=
  (Link.isotopic_toSphere_iff.2 leftTrefoil_isotopic_cliffordTrefoil).trans
    (cliffordTrefoil_toSphere_isotopic_torusKnot h)

/-- **The right-handed trefoil is the torus knot `T(3, 2)`.**  The mirror image
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)` of the trefoil of `ℝ³`, seen in the
3-sphere through the inverse stereographic projection, is isotopic to the torus knot with
parameters `(3, 2)`. -/
theorem rightTrefoil_toSphere_isotopic_torusKnot (h : Int.gcd 3 2 = 1) :
    rightTrefoil.toSphere.IsotopicB (torusKnot 3 2 h) :=
  (Link.isotopic_toSphere_iff.2 rightTrefoil_isotopic_cliffordTrefoil_mirror).trans
    (cliffordTrefoil_mirror_toSphere_isotopic_torusKnot h)

end TrefoilTorus

end Knot

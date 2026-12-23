/-
The chain of three circles in the 3-sphere: its complement is a pair of pants times a circle.
-/
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Surface.PointPush.Centre

/-!
# The chain of three circles

In the unit sphere of `ℝ⁴ = ℂ²`, with complex coordinates `(z, w)`, take the great circle
`w = 0`, the great circle `z = 0` and the circle `z = 1 / √2` parallel to the second one.  Each
of the last two circles is linked once with the first one and bounds a disc that misses the
other: the link is a chain of three circles, the connected sum of two Hopf links.

A point `(z, w)` of the sphere lies off the chain exactly when `w ≠ 0`, `z ≠ 0` and
`z ≠ 1 / √2`, and then `z / |w|` is a complex number different from `0` and `1` and `w / |w|` a
point of the unit circle.  This identifies the complement of the chain with the product of the
plane without two points, a pair of pants, and the circle.

## Main definitions and results

* `Knot.ChainLink.chainLink`: the chain of three circles, a link in the 3-sphere.
* `Knot.ChainLink.eq_chainLink`: a link with these three parametrized components is the chain.
* `Knot.ChainLink.mem_complement_iff`: the points of its complement.
* `Knot.ChainLink.homeomorph`: the homeomorphism of the product of the plane without `0` and `1`
  and the circle with the complement of the chain.
-/

open scoped Manifold ContDiff
open Metric Real Knot.SphereTube Surface.PointPush

noncomputable section

namespace Knot.ChainLink

/-- The three circles of the chain: the great circle `t ↦ (e^{it}, 0)`, the great circle
`t ↦ (0, e^{it})` and the circle `t ↦ (1, e^{it}) / √2` parallel to the second one. -/
def curve (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then torusPoint 1 0 t 0
  else if i = 1 then torusPoint 0 1 0 t
  else torusPoint (√2 / 2) (√2 / 2) 0 t

/-- The square of `√2 / 2` is `1 / 2`. -/
theorem sqrt_two_div_two_sq : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The number `√2 / 2` is positive. -/
theorem sqrt_two_div_two_pos : (0 : ℝ) < √2 / 2 := by positivity

/-- The three circles are smooth curves. -/
theorem contDiff_curve (i : Fin 3) : ContDiff ℝ ∞ (curve i) := by
  fin_cases i
  · exact torusPoint.contDiff contDiff_const contDiff_const contDiff_id contDiff_const
  · exact torusPoint.contDiff contDiff_const contDiff_const contDiff_const contDiff_id
  · exact torusPoint.contDiff contDiff_const contDiff_const contDiff_const contDiff_id

/-- The three circles lie on the unit sphere. -/
theorem curve_mem_sphere (i : Fin 3) (t : ℝ) :
    curve i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  fin_cases i
  · exact torusPoint.mem_sphere _ _ (by norm_num)
  · exact torusPoint.mem_sphere _ _ (by norm_num)
  · exact torusPoint.mem_sphere _ _ (by rw [sqrt_two_div_two_sq]; norm_num)

/-- The three circles have period `2π`. -/
theorem curve_periodic (i : Fin 3) : Function.Periodic (curve i) (2 * π) := by
  intro t
  fin_cases i
  · have h := torusPoint.add_int_mul_two_pi 1 0 t 0 1 0
    show torusPoint 1 0 (t + 2 * π) 0 = torusPoint 1 0 t 0
    simpa using h
  · have h := torusPoint.add_int_mul_two_pi 0 1 0 t 0 1
    show torusPoint 0 1 0 (t + 2 * π) = torusPoint 0 1 0 t
    simpa using h
  · have h := torusPoint.add_int_mul_two_pi (√2 / 2) (√2 / 2) 0 t 0 1
    show torusPoint (√2 / 2) (√2 / 2) 0 (t + 2 * π) = torusPoint (√2 / 2) (√2 / 2) 0 t
    simpa using h

/-- The velocity of the three circles vanishes nowhere. -/
theorem deriv_curve_ne_zero (i : Fin 3) (t : ℝ) : deriv (curve i) t ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have hr := sqrt_two_div_two_pos
  fin_cases i
  · exact torusPoint.deriv_ne_zero h1 h0 (Or.inl (by norm_num))
  · exact torusPoint.deriv_ne_zero h0 h1 (Or.inr (by norm_num))
  · exact torusPoint.deriv_ne_zero h0 h1 (Or.inr (by rw [mul_one]; exact hr.ne'))

/-- The coordinates of the points of the first circle. -/
theorem curve_zero_apply (t : ℝ) :
    curve 0 t 0 = cos t ∧ curve 0 t 1 = sin t ∧ curve 0 t 2 = 0 ∧ curve 0 t 3 = 0 := by
  show torusPoint 1 0 t 0 0 = _ ∧ torusPoint 1 0 t 0 1 = _ ∧ torusPoint 1 0 t 0 2 = _ ∧
    torusPoint 1 0 t 0 3 = _
  simp

/-- The coordinates of the points of the second circle. -/
theorem curve_one_apply (t : ℝ) :
    curve 1 t 0 = 0 ∧ curve 1 t 1 = 0 ∧ curve 1 t 2 = cos t ∧ curve 1 t 3 = sin t := by
  show torusPoint 0 1 0 t 0 = _ ∧ torusPoint 0 1 0 t 1 = _ ∧ torusPoint 0 1 0 t 2 = _ ∧
    torusPoint 0 1 0 t 3 = _
  simp

/-- The coordinates of the points of the third circle. -/
theorem curve_two_apply (t : ℝ) :
    curve 2 t 0 = √2 / 2 ∧ curve 2 t 1 = 0 ∧ curve 2 t 2 = √2 / 2 * cos t ∧
      curve 2 t 3 = √2 / 2 * sin t := by
  show torusPoint (√2 / 2) (√2 / 2) 0 t 0 = _ ∧ torusPoint (√2 / 2) (√2 / 2) 0 t 1 = _ ∧
    torusPoint (√2 / 2) (√2 / 2) 0 t 2 = _ ∧ torusPoint (√2 / 2) (√2 / 2) 0 t 3 = _
  simp

/-- The three circles are disjoint and each is injective modulo its period. -/
theorem curve_injective {i j : Fin 3} {s t : ℝ} (h : curve i s = curve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hr := sqrt_two_div_two_pos
  have h01 : ∀ a b : ℝ, curve 0 a ≠ curve 1 b := by
    intro a b hab
    obtain ⟨e0, e1, -, -⟩ := euclidean_four_ext_iff.1 hab
    rw [(curve_zero_apply a).1, (curve_one_apply b).1] at e0
    rw [(curve_zero_apply a).2.1, (curve_one_apply b).2.1] at e1
    have := sin_sq_add_cos_sq a
    rw [e0, e1] at this
    norm_num at this
  have h02 : ∀ a b : ℝ, curve 0 a ≠ curve 2 b := by
    intro a b hab
    obtain ⟨-, -, e2, e3⟩ := euclidean_four_ext_iff.1 hab
    rw [(curve_zero_apply a).2.2.1, (curve_two_apply b).2.2.1] at e2
    rw [(curve_zero_apply a).2.2.2, (curve_two_apply b).2.2.2] at e3
    have c0 : cos b = 0 := (mul_eq_zero.1 e2.symm).resolve_left hr.ne'
    have s0 : sin b = 0 := (mul_eq_zero.1 e3.symm).resolve_left hr.ne'
    have := sin_sq_add_cos_sq b
    rw [c0, s0] at this
    norm_num at this
  have h12 : ∀ a b : ℝ, curve 1 a ≠ curve 2 b := by
    intro a b hab
    obtain ⟨e0, -, -, -⟩ := euclidean_four_ext_iff.1 hab
    rw [(curve_one_apply a).1, (curve_two_apply b).1] at e0
    exact hr.ne e0
  fin_cases i <;> fin_cases j
  · refine ⟨rfl, ?_⟩
    have h' : torusPoint 1 0 s 0 = torusPoint 1 0 t 0 := h
    exact (torusPoint.eq_iff.1 h').1.resolve_left one_ne_zero
  · exact absurd h (h01 _ _)
  · exact absurd h (h02 _ _)
  · exact absurd h.symm (h01 _ _)
  · refine ⟨rfl, ?_⟩
    have h' : torusPoint 0 1 0 s = torusPoint 0 1 0 t := h
    exact (torusPoint.eq_iff.1 h').2.resolve_left one_ne_zero
  · exact absurd h (h12 _ _)
  · exact absurd h.symm (h02 _ _)
  · exact absurd h.symm (h12 _ _)
  · refine ⟨rfl, ?_⟩
    have h' : torusPoint (√2 / 2) (√2 / 2) 0 s = torusPoint (√2 / 2) (√2 / 2) 0 t := h
    exact (torusPoint.eq_iff.1 h').2.resolve_left hr.ne'

/-- The chain of three circles in the 3-sphere: the great circle `t ↦ (e^{it}, 0)`, numbered
`0`, and the two parallel circles `t ↦ (0, e^{it})` and `t ↦ (1, e^{it}) / √2`, numbered `1` and
`2`, each of which is linked once with the first and not with the other; a connected sum of two
Hopf links. -/
def chainLink : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  Link.ofSphereCurve curve contDiff_curve curve_mem_sphere curve_periodic deriv_curve_ne_zero
    (fun _ _ _ _ h => curve_injective h)

/-- The components of the chain are the three circles. -/
theorem chainLink_apply (i : Fin 3) (t : ℝ) :
    (chainLink i t : EuclideanSpace ℝ (Fin 4)) = curve i t := rfl

/-- The first circle of the chain is the great circle `t ↦ (e^{it}, 0)`. -/
theorem curve_zero_eq (t : ℝ) : curve 0 t = !₂[cos t, sin t, 0, 0] := by
  show torusPoint 1 0 t 0 = _
  rw [euclidean_four_ext_iff]
  simp

/-- The second circle of the chain is the great circle `t ↦ (0, e^{it})`. -/
theorem curve_one_eq (t : ℝ) : curve 1 t = !₂[0, 0, cos t, sin t] := by
  show torusPoint 0 1 0 t = _
  rw [euclidean_four_ext_iff]
  simp

/-- The third circle of the chain is the circle `t ↦ (1, e^{it}) / √2`. -/
theorem curve_two_eq (t : ℝ) :
    curve 2 t = !₂[√2 / 2, 0, √2 / 2 * cos t, √2 / 2 * sin t] := by
  show torusPoint (√2 / 2) (√2 / 2) 0 t = _
  rw [euclidean_four_ext_iff]
  simp

/-- A link in the 3-sphere whose three components are the circles `t ↦ (e^{it}, 0)`,
`t ↦ (0, e^{it})` and `t ↦ (1, e^{it}) / √2`, with these parametrizations, is the chain. -/
theorem eq_chainLink (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[√2 / 2, 0, √2 / 2 * cos t, √2 / 2 * sin t]) :
    L = chainLink := by
  refine Link.ext fun i t => Subtype.ext ?_
  fin_cases i
  · exact (h₀ t).trans (curve_zero_eq t).symm
  · exact (h₁ t).trans (curve_one_eq t).symm
  · exact (h₂ t).trans (curve_two_eq t).symm

/-- A point of the plane at distance `ρ` from the origin is `ρ e^{it}` for some `t`. -/
theorem exists_cos_sin {ρ a b : ℝ} (hρ : 0 < ρ) (h : a ^ 2 + b ^ 2 = ρ ^ 2) :
    ∃ t : ℝ, ρ * cos t = a ∧ ρ * sin t = b := by
  have hc : ‖(⟨a, b⟩ : ℂ)‖ = ρ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_sq hρ.le]
  have hc0 : (⟨a, b⟩ : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, hc]
    exact hρ
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hc0, hc]
    field_simp
  · rw [Complex.sin_arg, hc]
    field_simp

/-- The sum of the squares of the four coordinates of a point of the unit sphere. -/
theorem sum_sq_eq_one (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
  have h := p.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 := EuclideanSpace.norm_sq_eq p.1
  rw [h] at h2
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h2
  linarith

/-- A point of the 3-sphere lies off the chain exactly when, in the complex coordinates `(z, w)`
of `ℝ⁴ = ℂ²`, neither `w = 0` nor `z = 0` nor `z = 1 / √2`. -/
theorem mem_complement_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ chainLink.complement ↔
      wCoord p.1 ≠ 0 ∧ zCoord p.1 ≠ 0 ∧ zCoord p.1 ≠ ((√2 / 2 : ℝ) : ℂ) := by
  have hr := sqrt_two_div_two_pos
  have hs := sum_sq_eq_one p
  rw [Link.mem_complement]
  constructor
  · intro h
    refine ⟨fun hw => ?_, fun hz => ?_, fun hz => ?_⟩
    · have h2 : p.1 2 = 0 := congrArg Complex.re hw
      have h3 : p.1 3 = 0 := congrArg Complex.im hw
      obtain ⟨t, ht0, ht1⟩ := exists_cos_sin (ρ := 1) (a := p.1 0) (b := p.1 1) one_pos
        (by rw [h2, h3] at hs; linarith)
      refine h 0 t (Subtype.ext ?_)
      rw [chainLink_apply, euclidean_four_ext_iff, (curve_zero_apply t).1,
        (curve_zero_apply t).2.1, (curve_zero_apply t).2.2.1, (curve_zero_apply t).2.2.2]
      exact ⟨by linarith, by linarith, h2.symm, h3.symm⟩
    · have h0 : p.1 0 = 0 := congrArg Complex.re hz
      have h1 : p.1 1 = 0 := congrArg Complex.im hz
      obtain ⟨t, ht0, ht1⟩ := exists_cos_sin (ρ := 1) (a := p.1 2) (b := p.1 3) one_pos
        (by rw [h0, h1] at hs; linarith)
      refine h 1 t (Subtype.ext ?_)
      rw [chainLink_apply, euclidean_four_ext_iff, (curve_one_apply t).1,
        (curve_one_apply t).2.1, (curve_one_apply t).2.2.1, (curve_one_apply t).2.2.2]
      exact ⟨h0.symm, h1.symm, by linarith, by linarith⟩
    · have h0 : p.1 0 = √2 / 2 := congrArg Complex.re hz
      have h1 : p.1 1 = 0 := by
        have := congrArg Complex.im hz
        simpa [zCoord] using this
      obtain ⟨t, ht0, ht1⟩ := exists_cos_sin (ρ := √2 / 2) (a := p.1 2) (b := p.1 3) hr
        (by rw [h0, h1, sqrt_two_div_two_sq] at hs; rw [sqrt_two_div_two_sq]; linarith)
      refine h 2 t (Subtype.ext ?_)
      rw [chainLink_apply, euclidean_four_ext_iff, (curve_two_apply t).1,
        (curve_two_apply t).2.1, (curve_two_apply t).2.2.1, (curve_two_apply t).2.2.2]
      exact ⟨h0.symm, h1.symm, ht0, ht1⟩
  · rintro ⟨hw, hz, hz'⟩ i t hp
    have hp' : curve i t = p.1 := congrArg Subtype.val hp
    fin_cases i
    · refine hw (Complex.ext ?_ ?_)
      · show p.1 2 = 0
        rw [← hp']
        exact (curve_zero_apply t).2.2.1
      · show p.1 3 = 0
        rw [← hp']
        exact (curve_zero_apply t).2.2.2
    · refine hz (Complex.ext ?_ ?_)
      · show p.1 0 = 0
        rw [← hp']
        exact (curve_one_apply t).1
      · show p.1 1 = 0
        rw [← hp']
        exact (curve_one_apply t).2.1
    · refine hz' (Complex.ext ?_ ?_)
      · show p.1 0 = ((√2 / 2 : ℝ) : ℂ).re
        rw [← hp', Complex.ofReal_re]
        exact (curve_two_apply t).1
      · show p.1 1 = ((√2 / 2 : ℝ) : ℂ).im
        rw [← hp', Complex.ofReal_im]
        exact (curve_two_apply t).2.1

/-- The point `(ζ, u) / √(|ζ|² + |u|²)` of `ℝ⁴ = ℂ²`. -/
def point (ζ u : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (√(‖ζ‖ ^ 2 + ‖u‖ ^ 2))⁻¹ • !₂[ζ.re, ζ.im, u.re, u.im]

/-- The first complex coordinate of the point `(ζ, u) / √(|ζ|² + |u|²)`. -/
theorem zCoord_point (ζ u : ℂ) :
    zCoord (point ζ u) = ((√(‖ζ‖ ^ 2 + ‖u‖ ^ 2))⁻¹ : ℝ) * ζ := by
  apply Complex.ext <;> simp [zCoord, point]

/-- The second complex coordinate of the point `(ζ, u) / √(|ζ|² + |u|²)`. -/
theorem wCoord_point (ζ u : ℂ) :
    wCoord (point ζ u) = ((√(‖ζ‖ ^ 2 + ‖u‖ ^ 2))⁻¹ : ℝ) * u := by
  apply Complex.ext <;> simp [wCoord, point]

/-- The norm `√(|ζ|² + |u|²)` of a pair with `ζ ≠ 0` is positive. -/
theorem sqrt_pos_of_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) : 0 < √(‖ζ‖ ^ 2 + ‖u‖ ^ 2) :=
  Real.sqrt_pos.2 (by have := norm_pos_iff.2 hζ; positivity)

/-- The point `(ζ, u) / √(|ζ|² + |u|²)`, for `ζ ≠ 0`, lies on the unit sphere. -/
theorem point_mem_sphere {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) :
    point ζ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := sqrt_pos_of_ne_zero hζ u
  rw [mem_sphere_zero_iff_norm, point, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h),
    EuclideanSpace.norm_eq]
  have e : ∑ i : Fin 4, ‖(!₂[ζ.re, ζ.im, u.re, u.im] : EuclideanSpace ℝ (Fin 4)) i‖ ^ 2 =
      ‖ζ‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    ring
  rw [e]
  exact inv_mul_cancel₀ h.ne'

/-- Scaling both complex numbers by a positive real number does not change the point. -/
theorem point_smul {c : ℝ} (hc : 0 < c) (ζ u : ℂ) : point (c * ζ) (c * u) = point ζ u := by
  have e : √(‖(c : ℂ) * ζ‖ ^ 2 + ‖(c : ℂ) * u‖ ^ 2) = c * √(‖ζ‖ ^ 2 + ‖u‖ ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_pow, mul_pow,
      ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [point, point, e, euclidean_four_ext_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The sum of the squared norms of the two complex coordinates of a point of the sphere. -/
theorem norm_zCoord_sq_add (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖zCoord p.1‖ ^ 2 + ‖wCoord p.1‖ ^ 2 = 1 := by
  have hs := sum_sq_eq_one p
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  show p.1 0 * p.1 0 + p.1 1 * p.1 1 + (p.1 2 * p.1 2 + p.1 3 * p.1 3) = 1
  linarith

/-- A point of the unit sphere is recovered from its two complex coordinates. -/
theorem point_zCoord_wCoord (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    point (zCoord p.1) (wCoord p.1) = p.1 := by
  rw [point, norm_zCoord_sq_add p, Real.sqrt_one, inv_one, one_smul, euclidean_four_ext_iff]
  exact ⟨rfl, rfl, rfl, rfl⟩


/-- For `ζ` different from `0` and `1` and `u` on the unit circle, the point
`(ζ, u) / √(|ζ|² + 1)` of the 3-sphere lies off the chain. -/
theorem point_mem_complement (ζ : twicePuncturedPlane) (u : Circle) :
    (⟨point ζ u, point_mem_sphere (coe_ne_zero ζ) u⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      chainLink.complement := by
  have hN := sqrt_pos_of_ne_zero (coe_ne_zero ζ) (u : ℂ)
  have hNc : (((√(‖(ζ : ℂ)‖ ^ 2 + ‖(u : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_pos.2 hN).ne'
  rw [mem_complement_iff]
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [wCoord_point]
    exact mul_ne_zero hNc (Circle.coe_ne_zero u)
  · rw [zCoord_point]
    exact mul_ne_zero hNc (coe_ne_zero ζ)
  · rw [zCoord_point] at h
    set N := √(‖(ζ : ℂ)‖ ^ 2 + ‖(u : ℂ)‖ ^ 2) with hNdef
    have hr := sqrt_two_div_two_pos
    have hζ : (ζ : ℂ) = ((√2 / 2 * N : ℝ) : ℂ) := by
      have h2 : (ζ : ℂ) = (N : ℂ) * (((N⁻¹ : ℝ) : ℂ) * ζ) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hN.ne', Complex.ofReal_one, one_mul]
      rw [h2, h, ← Complex.ofReal_mul, mul_comm]
    have hn : ‖(ζ : ℂ)‖ = √2 / 2 * N := by
      rw [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hr hN)]
    have hN2 : N ^ 2 = ‖(ζ : ℂ)‖ ^ 2 + 1 := by
      rw [hNdef, Real.sq_sqrt (by positivity), Circle.norm_coe, one_pow]
    have h1 : (√2 / 2 * N) ^ 2 = 1 := by
      have := sqrt_two_div_two_sq
      rw [hn] at hN2
      nlinarith
    have h3 : √2 / 2 * N = 1 := by
      have h4 : (√2 / 2 * N - 1) * (√2 / 2 * N + 1) = 0 := by ring_nf; ring_nf at h1; linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith
      · linarith [mul_pos hr hN]
    rw [h3, Complex.ofReal_one] at hζ
    exact coe_ne_one ζ hζ

/-- The first coordinate of the homeomorphism: the point `(z, w)` goes to `z / |w|`. -/
def toPlane (p : chainLink.complement) : twicePuncturedPlane :=
  ⟨zCoord p.1.1 / (‖wCoord p.1.1‖ : ℂ), by
    obtain ⟨hw, hz, hz'⟩ := (mem_complement_iff p.1).1 p.2
    have hw' : (‖wCoord p.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    refine mem_twicePuncturedPlane.2 ⟨div_ne_zero hz hw', fun h => hz' ?_⟩
    have h1 : zCoord p.1.1 = (‖wCoord p.1.1‖ : ℂ) := by
      rw [div_eq_iff hw', one_mul] at h
      exact h
    have h2 : ‖zCoord p.1.1‖ = ‖wCoord p.1.1‖ := by
      conv_lhs => rw [h1]
      rw [Complex.norm_real, norm_norm]
    have h3 := norm_zCoord_sq_add p.1
    rw [h2] at h3
    have h4 : ‖wCoord p.1.1‖ = √2 / 2 := by
      have h5 : (‖wCoord p.1.1‖ - √2 / 2) * (‖wCoord p.1.1‖ + √2 / 2) = 0 := by
        have := sqrt_two_div_two_sq
        ring_nf
        ring_nf at this h3
        linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · linarith [norm_nonneg (wCoord p.1.1), sqrt_two_div_two_pos]
    rw [h1, h4]⟩

/-- The second coordinate of the homeomorphism: the point `(z, w)` goes to `w / |w|`. -/
def toCircle (p : chainLink.complement) : Circle :=
  Surface.Disc.direction ⟨wCoord p.1.1, ((mem_complement_iff p.1).1 p.2).1⟩

/-- The point `(ζ, u) / √(|ζ|² + |u|²)` depends continuously on `ζ ≠ 0` and `u`. -/
theorem continuous_point {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => point (f x) (g x) := by
  unfold point
  have h1 : Continuous fun x => (f x).re := Complex.continuous_re.comp hf
  have h2 : Continuous fun x => (f x).im := Complex.continuous_im.comp hf
  have h3 : Continuous fun x => (g x).re := Complex.continuous_re.comp hg
  have h4 : Continuous fun x => (g x).im := Complex.continuous_im.comp hg
  refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun x =>
    (sqrt_pos_of_ne_zero (h0 x) _).ne') ?_
  fun_prop

/-- **The complement of the chain is a pair of pants times a circle.**  The pair `(ζ, u)` of a
complex number `ζ` different from `0` and `1` and a point `u` of the unit circle goes to the point
`(ζ, u) / √(|ζ|² + 1)` of the 3-sphere; a point `(z, w)` off the chain comes from
`(z / |w|, w / |w|)`. -/
def homeomorph : twicePuncturedPlane × Circle ≃ₜ chainLink.complement where
  toFun q := ⟨⟨point q.1 q.2, point_mem_sphere (coe_ne_zero q.1) q.2⟩,
    point_mem_complement q.1 q.2⟩
  invFun p := (toPlane p, toCircle p)
  left_inv q := by
    have hN := sqrt_pos_of_ne_zero (coe_ne_zero q.1) (q.2 : ℂ)
    have hNc : (((√(‖(q.1 : ℂ)‖ ^ 2 + ‖(q.2 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_pos.2 hN).ne'
    have hw : ‖wCoord (point q.1 q.2)‖ = (√(‖(q.1 : ℂ)‖ ^ 2 + ‖(q.2 : ℂ)‖ ^ 2))⁻¹ := by
      rw [wCoord_point, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN),
        Circle.norm_coe, mul_one]
    refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
    · show zCoord (point q.1 q.2) / (‖wCoord (point q.1 q.2)‖ : ℂ) = q.1
      rw [hw, zCoord_point, mul_div_cancel_left₀ _ hNc]
    · show wCoord (point q.1 q.2) / (‖wCoord (point q.1 q.2)‖ : ℂ) = q.2
      rw [hw, wCoord_point, mul_div_cancel_left₀ _ hNc]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have hw : 0 < ‖wCoord p.1.1‖ := norm_pos_iff.2 ((mem_complement_iff p.1).1 p.2).1
    show point (zCoord p.1.1 / (‖wCoord p.1.1‖ : ℂ)) (wCoord p.1.1 / (‖wCoord p.1.1‖ : ℂ)) = p.1.1
    rw [div_eq_inv_mul, div_eq_inv_mul, ← Complex.ofReal_inv, point_smul (inv_pos.2 hw),
      point_zCoord_wCoord]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_point (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) fun q => coe_ne_zero q.1
  continuous_invFun := by
    have hz : Continuous fun p : chainLink.complement => zCoord p.1.1 :=
      differentiable_zCoord.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hw : Continuous fun p : chainLink.complement => wCoord p.1.1 :=
      differentiable_wCoord.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact hz.div (Complex.continuous_ofReal.comp hw.norm) fun p =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((mem_complement_iff p.1).1 p.2).1)
    · exact Surface.Disc.continuous_direction.comp (Continuous.subtype_mk hw _)

/-- The base point of the complement of the chain: the point `(1, 2) / √5`. -/
def base : chainLink.complement := homeomorph (pantsBase, 1)

end Knot.ChainLink

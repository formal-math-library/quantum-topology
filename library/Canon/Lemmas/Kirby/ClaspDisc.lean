/-
The clasp link of the 3-sphere: two unlinked components that cannot be split.
-/
import Canon.Knot.Sphere
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.ClaspPattern
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Kirby.HopfDisc

/-!
# The clasp link

The clasp link is a link with two components in the unit sphere `S³` of `ℝ⁴ = ℂ²`, of the type
of the Whitehead link.  Its component `0` is the great circle `t ↦ (e^{it}, 0)`.  The complement
of this circle is the open solid torus `{(z, w) : w ≠ 0}`, with the angle of `w` as circle
coordinate and `z / |w|` as disc coordinate, and the component `1` is the clasp knot
`Knot.Pattern.claspCurve` of this solid torus,

`t ↦ ((sin t / 2) e^{i (3π/8) cos t}, e^{i (3π/2) cos t}) / √(1 + sin² t / 4)`.

The two components have linking number `0`: the component `1` is the boundary of a singular
disc in the solid torus.  But the component `1` is not the boundary of an embedded disc that
misses the component `0`, because the clasp knot lies in no ball of the solid torus.  So the
linking number does not detect that a component is split from the others.

## Main definitions

* `Kirby.claspAxisCurve`, `Kirby.claspKnotCurve`: the two components as curves in `ℝ⁴`.
* `Kirby.claspLink`: the clasp link.
* `Kirby.claspDisc`: a singular disc bounded by the component `1` in the complement of the
  component `0`.

## Main results

* `Kirby.sphereLinkingNumber_claspLink`: all linking numbers of the clasp link vanish.
* `Kirby.not_exists_disc_claspLink_one`: the component `1` bounds no embedded disc that misses the
  component `0`.
-/

open scoped Manifold ContDiff
open Metric Real Set

noncomputable section

namespace Kirby

/-! ### Polar points with moving radii -/

/-- The velocity of a curve of polar points `s ↦ (r₁(s) e^{i f(s)}, r₂(s) e^{i g(s)})`: the
polar point with radii `r₁'`, `r₂'` at the same angles plus the polar point with radii
`r₁ f'`, `r₂ g'` at the angles advanced by a quarter turn. -/
theorem hasDerivAt_torusPoint {r₁ r₂ f g : ℝ → ℝ} {r₁' r₂' f' g' t : ℝ}
    (h₁ : HasDerivAt r₁ r₁' t) (h₂ : HasDerivAt r₂ r₂' t) (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => Knot.torusPoint (r₁ s) (r₂ s) (f s) (g s))
      (Knot.torusPoint r₁' r₂' (f t) (g t) +
        Knot.torusPoint (r₁ t * f') (r₂ t * g') (f t + π / 2) (g t + π / 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · change HasDerivAt (fun s => r₁ s * cos (f s))
      (r₁' * cos (f t) + r₁ t * f' * cos (f t + π / 2)) t
    rw [cos_add_pi_div_two]
    exact (h₁.mul hf.cos).congr_deriv (by ring)
  · change HasDerivAt (fun s => r₁ s * sin (f s))
      (r₁' * sin (f t) + r₁ t * f' * sin (f t + π / 2)) t
    rw [sin_add_pi_div_two]
    exact (h₁.mul hf.sin).congr_deriv (by ring)
  · change HasDerivAt (fun s => r₂ s * cos (g s))
      (r₂' * cos (g t) + r₂ t * g' * cos (g t + π / 2)) t
    rw [cos_add_pi_div_two]
    exact (h₂.mul hg.cos).congr_deriv (by ring)
  · change HasDerivAt (fun s => r₂ s * sin (g s))
      (r₂' * sin (g t) + r₂ t * g' * sin (g t + π / 2)) t
    rw [sin_add_pi_div_two]
    exact (h₂.mul hg.sin).congr_deriv (by ring)

/-- A polar point plus a polar point at the angles advanced by a quarter turn vanishes only if
all four radii vanish. -/
theorem eq_zero_of_torusPoint_add_eq_zero {a b c d θ ψ : ℝ}
    (h : Knot.torusPoint a b θ ψ + Knot.torusPoint c d (θ + π / 2) (ψ + π / 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [PiLp.add_apply, PiLp.zero_apply, Knot.torusPoint.apply_zero,
    Knot.torusPoint.apply_one, Knot.torusPoint.apply_two, Knot.torusPoint.apply_three,
    cos_add_pi_div_two, sin_add_pi_div_two] at h0 h1 h2 h3
  have e1 := sin_sq_add_cos_sq θ
  have e2 := sin_sq_add_cos_sq ψ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : a = (a * cos θ + c * -sin θ) * cos θ + (a * sin θ + c * cos θ) * sin θ := by
      linear_combination (-a) * e1
    rw [this, h0, h1]; ring
  · have : b = (b * cos ψ + d * -sin ψ) * cos ψ + (b * sin ψ + d * cos ψ) * sin ψ := by
      linear_combination (-b) * e2
    rw [this, h2, h3]; ring
  · have : c = (a * sin θ + c * cos θ) * cos θ - (a * cos θ + c * -sin θ) * sin θ := by
      linear_combination (-c) * e1
    rw [this, h0, h1]; ring
  · have : d = (b * sin ψ + d * cos ψ) * cos ψ - (b * cos ψ + d * -sin ψ) * sin ψ := by
      linear_combination (-d) * e2
    rw [this, h2, h3]; ring

/-- A polar point whose second radius does not vanish is not a polar point whose second radius
vanishes. -/
theorem torusPoint_ne_of_ne_zero {r₁ r₂ θ ψ a θ' ψ' : ℝ} (h : r₂ ≠ 0) :
    Knot.torusPoint r₁ r₂ θ ψ ≠ Knot.torusPoint a 0 θ' ψ' := by
  intro e
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) e
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) e
  simp only [Knot.torusPoint.apply_two, Knot.torusPoint.apply_three, zero_mul] at h2 h3
  have hc : cos ψ = 0 := (mul_eq_zero.1 h2).resolve_left h
  have hs : sin ψ = 0 := (mul_eq_zero.1 h3).resolve_left h
  have := sin_sq_add_cos_sq ψ
  rw [hc, hs] at this
  norm_num at this

/-! ### The two curves -/

/-- The factor `1 / √(1 + y² / 4)` that brings the point `(y / 2, 1)` of the plane to the unit
circle. -/
def claspRadius (y : ℝ) : ℝ :=
  1 / √(1 + y ^ 2 / 4)

/-- The normalising factor is positive. -/
theorem claspRadius_pos (y : ℝ) : 0 < claspRadius y := by
  unfold claspRadius
  positivity

/-- The radii `(y / 2) / √(1 + y² / 4)` and `1 / √(1 + y² / 4)` have squares adding up to `1`. -/
theorem claspRadius_sq_add_sq (y : ℝ) : (y / 2 * claspRadius y) ^ 2 + claspRadius y ^ 2 = 1 := by
  have h : (0 : ℝ) < 1 + y ^ 2 / 4 := by positivity
  unfold claspRadius
  rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- The normalising factor is a smooth function. -/
theorem contDiff_claspRadius {n : WithTop ℕ∞} : ContDiff ℝ n claspRadius := by
  unfold claspRadius
  have h : ∀ y : ℝ, 1 + y ^ 2 / 4 ≠ 0 := fun y => by positivity
  exact contDiff_const.div (ContDiff.sqrt (by fun_prop) h)
    fun y => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The component `0` of the clasp link as a curve in `ℝ⁴ = ℂ²`: the great circle
`t ↦ (e^{it}, 0)`. -/
def claspAxisCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint 1 0 t 0

/-- The component `1` of the clasp link as a curve in `ℝ⁴ = ℂ²`:
`t ↦ ((sin t / 2) e^{i (3π/8) cos t}, e^{i (3π/2) cos t}) / √(1 + sin² t / 4)`. -/
def claspKnotCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint (sin t / 2 * claspRadius (sin t)) (claspRadius (sin t))
    (3 * π / 8 * cos t) (3 * π / 2 * cos t)

/-- The singular disc bounded by the component `1` of the clasp link, as a map of the plane into
`ℝ⁴ = ℂ²`: `x + i y ↦ ((y / 2) e^{i (3π/8) x}, e^{i (3π/2) x}) / √(1 + y² / 4)`. -/
def claspDiscFun (u : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  Knot.torusPoint (u.im / 2 * claspRadius u.im) (claspRadius u.im)
    (3 * π / 8 * u.re) (3 * π / 2 * u.re)

/-- On the unit circle the singular disc is the component `1` of the clasp link. -/
theorem claspDiscFun_exp (t : ℝ) :
    claspDiscFun (Complex.exp (t * Complex.I)) = claspKnotCurve t := by
  unfold claspDiscFun claspKnotCurve
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The singular disc is a smooth map into `ℝ⁴`. -/
theorem contDiff_claspDiscFun {n : WithTop ℕ∞} : ContDiff ℝ n claspDiscFun := by
  have hre : ContDiff ℝ n fun u : ℂ => u.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n fun u : ℂ => u.im := Complex.imCLM.contDiff
  have hr : ContDiff ℝ n fun u : ℂ => claspRadius u.im := contDiff_claspRadius.comp him
  exact Knot.torusPoint.contDiff ((him.div_const 2).mul hr) hr (contDiff_const.mul hre)
    (contDiff_const.mul hre)

/-- The singular disc lies on the unit sphere. -/
theorem claspDiscFun_mem_sphere (u : ℂ) :
    claspDiscFun u ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.torusPoint.mem_sphere _ _ (claspRadius_sq_add_sq u.im)

/-- The singular disc does not meet the component `0` of the clasp link. -/
theorem claspDiscFun_ne_claspAxisCurve (u : ℂ) (t : ℝ) : claspDiscFun u ≠ claspAxisCurve t :=
  torusPoint_ne_of_ne_zero (claspRadius_pos u.im).ne'

/-- The component `0` of the clasp link is a smooth curve. -/
theorem contDiff_claspAxisCurve {n : WithTop ℕ∞} : ContDiff ℝ n claspAxisCurve :=
  Knot.torusPoint.contDiff contDiff_const contDiff_const contDiff_id contDiff_const

/-- The component `1` of the clasp link is a smooth curve. -/
theorem contDiff_claspKnotCurve {n : WithTop ℕ∞} : ContDiff ℝ n claspKnotCurve := by
  have hr : ContDiff ℝ n fun t : ℝ => claspRadius (sin t) := contDiff_claspRadius.comp contDiff_sin
  exact Knot.torusPoint.contDiff ((contDiff_sin.div_const 2).mul hr) hr
    (contDiff_const.mul contDiff_cos) (contDiff_const.mul contDiff_cos)

/-- The component `0` of the clasp link lies on the unit sphere. -/
theorem claspAxisCurve_mem_sphere (t : ℝ) :
    claspAxisCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.torusPoint.mem_sphere _ _ (by norm_num)

/-- The component `1` of the clasp link lies on the unit sphere. -/
theorem claspKnotCurve_mem_sphere (t : ℝ) :
    claspKnotCurve t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.torusPoint.mem_sphere _ _ (claspRadius_sq_add_sq (sin t))

/-- The component `0` of the clasp link has period `2π`. -/
theorem claspAxisCurve_periodic : Function.Periodic claspAxisCurve (2 * π) := fun t => by
  have h := Knot.torusPoint.add_int_mul_two_pi 1 0 t 0 1 0
  simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h
  exact h

/-- The component `1` of the clasp link has period `2π`. -/
theorem claspKnotCurve_periodic : Function.Periodic claspKnotCurve (2 * π) := fun t => by
  unfold claspKnotCurve
  rw [sin_add_two_pi, cos_add_two_pi]

/-- The velocity of the component `0` of the clasp link vanishes nowhere. -/
theorem deriv_claspAxisCurve_ne_zero (t : ℝ) : deriv claspAxisCurve t ≠ 0 :=
  Knot.torusPoint.deriv_ne_zero (hasDerivAt_id t) (hasDerivAt_const t (0 : ℝ))
    (Or.inl (by norm_num))

/-- The velocity of the component `1` of the clasp link vanishes nowhere: where the angle
`(3π/2) cos t` of the second coordinate is stationary, `sin t = 0` and the first radius
`(sin t / 2) / √(1 + sin² t / 4)` is not. -/
theorem deriv_claspKnotCurve_ne_zero (t : ℝ) : deriv claspKnotCurve t ≠ 0 := by
  have hr : HasDerivAt (fun s : ℝ => claspRadius (sin s))
      (deriv (fun s : ℝ => claspRadius (sin s)) t) t :=
    (((contDiff_claspRadius (n := 1)).comp contDiff_sin).differentiable one_ne_zero t).hasDerivAt
  have h₁ : HasDerivAt (fun s : ℝ => sin s / 2 * claspRadius (sin s))
      (cos t / 2 * claspRadius (sin t) +
        sin t / 2 * deriv (fun s : ℝ => claspRadius (sin s)) t) t :=
    ((hasDerivAt_sin t).div_const 2).mul hr
  have hf : HasDerivAt (fun s : ℝ => 3 * π / 8 * cos s) (3 * π / 8 * -sin t) t :=
    (hasDerivAt_cos t).const_mul _
  have hg : HasDerivAt (fun s : ℝ => 3 * π / 2 * cos s) (3 * π / 2 * -sin t) t :=
    (hasDerivAt_cos t).const_mul _
  have h := hasDerivAt_torusPoint h₁ hr hf hg
  intro h0
  have h0' : deriv claspKnotCurve t = _ := h.deriv
  rw [h0] at h0'
  obtain ⟨ha, -, -, hd⟩ := eq_zero_of_torusPoint_add_eq_zero h0'.symm
  have hρ := claspRadius_pos (sin t)
  have hs : sin t = 0 := by
    rcases mul_eq_zero.1 hd with h1 | h1
    · exact absurd h1 hρ.ne'
    · have hpi := pi_pos
      have h2 : 3 * π / 2 ≠ 0 := by positivity
      simpa using (mul_eq_zero.1 h1).resolve_left h2
  rw [hs, zero_div, zero_mul, add_zero] at ha
  have hc : cos t = 0 := by
    rcases mul_eq_zero.1 ha with h1 | h1
    · linarith
    · exact absurd h1 (claspRadius_pos _).ne'
  have := sin_sq_add_cos_sq t
  rw [hs, hc] at this
  norm_num at this

/-! ### The clasp knot of the solid torus around the second axis -/

open Knot.SphereTube (zCoord wCoord)

/-- The first complex coordinate of a polar point. -/
theorem zCoord_torusPoint (r₁ r₂ θ ψ : ℝ) :
    zCoord (Knot.torusPoint r₁ r₂ θ ψ) = (r₁ : ℂ) * Complex.exp (θ * Complex.I) := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The second complex coordinate of a polar point. -/
theorem wCoord_torusPoint (r₁ r₂ θ ψ : ℝ) :
    wCoord (Knot.torusPoint r₁ r₂ θ ψ) = (r₂ : ℂ) * Complex.exp (ψ * Complex.I) := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The circle coordinate of the clasp knot of the solid torus at the point `e^{it}`. -/
theorem coe_claspCurve_exp_fst (t : ℝ) :
    ((Knot.Pattern.claspCurve (Circle.exp t)).1 : ℂ) =
      Complex.exp (((3 * π / 2 * cos t : ℝ) : ℂ) * Complex.I) := by
  rw [Knot.Pattern.claspCurve_fst, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The disc coordinate of the clasp knot of the solid torus at the point `e^{it}`. -/
theorem coe_claspCurve_exp_snd (t : ℝ) :
    ((Knot.Pattern.claspCurve (Circle.exp t)).2 : ℂ) =
      ((sin t / 2 : ℝ) : ℂ) * Complex.exp (((3 * π / 8 * cos t : ℝ) : ℂ) * Complex.I) := by
  rw [Knot.Pattern.claspCurve_snd, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The second complex coordinate of the component `1` of the clasp link is a positive multiple
of the circle coordinate of the clasp knot of the solid torus. -/
theorem wCoord_claspKnotCurve (t : ℝ) :
    wCoord (claspKnotCurve t) =
      (claspRadius (sin t) : ℂ) * ((Knot.Pattern.claspCurve (Circle.exp t)).1 : ℂ) := by
  rw [coe_claspCurve_exp_fst, claspKnotCurve, wCoord_torusPoint]

/-- The first complex coordinate of the component `1` of the clasp link is the same positive
multiple of the disc coordinate of the clasp knot of the solid torus. -/
theorem zCoord_claspKnotCurve (t : ℝ) :
    zCoord (claspKnotCurve t) =
      (claspRadius (sin t) : ℂ) * ((Knot.Pattern.claspCurve (Circle.exp t)).2 : ℂ) := by
  rw [coe_claspCurve_exp_snd, claspKnotCurve, zCoord_torusPoint]
  push_cast
  ring

/-- A point `(ρ W, ρ ζ)` of `ℂ²` with `ρ > 0` and `|ζ| = 1` determines `ζ` and `W`. -/
theorem eq_of_ofReal_mul_eq {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') {ζ ζ' : Circle} {W W' : ℂ}
    (h₁ : (ρ : ℂ) * (ζ : ℂ) = (ρ' : ℂ) * (ζ' : ℂ)) (h₂ : (ρ : ℂ) * W = (ρ' : ℂ) * W') :
    ζ = ζ' ∧ W = W' := by
  have hn := congrArg norm h₁
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ, abs_of_pos hρ'] at hn
  subst hn
  have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  exact ⟨Circle.ext (mul_left_cancel₀ h0 h₁), mul_left_cancel₀ h0 h₂⟩

/-- Two parameters of the component `0` of the clasp link with the same image differ by a
multiple of `2π`. -/
theorem claspAxisCurve_injective {s t : ℝ} (h : claspAxisCurve s = claspAxisCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) :=
  (Knot.torusPoint.eq_iff.1 h).1.resolve_left one_ne_zero

/-- Two parameters of the component `1` of the clasp link with the same image differ by a
multiple of `2π`, because the clasp knot of the solid torus is an injective curve. -/
theorem claspKnotCurve_injective {s t : ℝ} (h : claspKnotCurve s = claspKnotCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hw := congrArg wCoord h
  have hz := congrArg zCoord h
  rw [wCoord_claspKnotCurve, wCoord_claspKnotCurve] at hw
  rw [zCoord_claspKnotCurve, zCoord_claspKnotCurve] at hz
  obtain ⟨h1, h2⟩ := eq_of_ofReal_mul_eq (claspRadius_pos _) (claspRadius_pos _) hw hz
  have h3 : Circle.exp s = Circle.exp t :=
    Knot.Pattern.injective_claspCurve (Prod.ext h1 (Subtype.ext h2))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
  exact ⟨m, by rw [hm]; ring⟩

/-- The two components of the clasp link are disjoint. -/
theorem claspKnotCurve_ne_claspAxisCurve (s t : ℝ) : claspKnotCurve s ≠ claspAxisCurve t :=
  torusPoint_ne_of_ne_zero (claspRadius_pos (sin s)).ne'

/-- Points of the two curves of the clasp link coincide only on the same curve and at
parameters that differ by a multiple of `2π`. -/
theorem claspCurves_injective : ∀ (i j : Fin 2) (s t : ℝ),
    ![claspAxisCurve, claspKnotCurve] i s = ![claspAxisCurve, claspKnotCurve] j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro s t h
    exact ⟨rfl, claspAxisCurve_injective h⟩
  · intro s t h
    exact absurd h.symm (claspKnotCurve_ne_claspAxisCurve t s)
  · intro s t h
    exact absurd h (claspKnotCurve_ne_claspAxisCurve s t)
  · intro s t h
    exact ⟨rfl, claspKnotCurve_injective h⟩

/-! ### The clasp link -/

/-- The clasp link of the 3-sphere `S³ ⊂ ℂ²`, a link with two components of the type of the
Whitehead link.  The component `0` is the great circle `t ↦ (e^{it}, 0)`, and the component `1`
is the curve `t ↦ ((sin t / 2) e^{i (3π/8) cos t}, e^{i (3π/2) cos t}) / √(1 + sin² t / 4)`:
the clasp knot `Knot.Pattern.claspCurve` of the solid torus `{w ≠ 0}`, the complement of the
component `0`, whose circle coordinate is the angle of `w` and whose disc coordinate is
`z / |w|`. -/
def claspLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Knot.Link.ofSphereCurve ![claspAxisCurve, claspKnotCurve]
    (Fin.forall_fin_two.2 ⟨contDiff_claspAxisCurve, contDiff_claspKnotCurve⟩)
    (Fin.forall_fin_two.2 ⟨claspAxisCurve_mem_sphere, claspKnotCurve_mem_sphere⟩)
    (Fin.forall_fin_two.2 ⟨claspAxisCurve_periodic, claspKnotCurve_periodic⟩)
    (Fin.forall_fin_two.2 ⟨deriv_claspAxisCurve_ne_zero, deriv_claspKnotCurve_ne_zero⟩)
    claspCurves_injective

/-- The point of `ℝ⁴` at the parameter `t` of the component `0` of the clasp link. -/
theorem coe_claspLink_zero (t : ℝ) :
    ((claspLink 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      claspAxisCurve t :=
  rfl

/-- The point of `ℝ⁴` at the parameter `t` of the component `1` of the clasp link. -/
theorem coe_claspLink_one (t : ℝ) :
    ((claspLink 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      claspKnotCurve t :=
  rfl

/-! ### The linking numbers vanish -/

/-- The singular disc bounded by the component `1` of the clasp link, as a map of the plane into
the 3-sphere: `x + i y ↦ ((y / 2) e^{i (3π/8) x}, e^{i (3π/2) x}) / √(1 + y² / 4)`.  In the
solid torus `{w ≠ 0}` it is the image of the flat disc spanned by the ellipse that covers the
clasp knot; it is not injective. -/
def claspDisc (u : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨claspDiscFun u, claspDiscFun_mem_sphere u⟩

/-- The singular disc is a smooth map into the 3-sphere. -/
theorem contMDiff_claspDisc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ claspDisc := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact contDiff_claspDiscFun.contMDiff.codRestrict_sphere claspDiscFun_mem_sphere

/-- **The components of the clasp link are not linked**: all its linking numbers vanish.  The
component `1` is the boundary of a singular disc that does not meet the component `0`. -/
theorem sphereLinkingNumber_claspLink (i j : Fin 2) : claspLink.sphereLinkingNumber i j = 0 := by
  have h01 : claspLink.sphereLinkingNumber 0 1 = 0 :=
    Knot.Link.sphereLinkingNumber_eq_zero_of_disc claspLink 0 1 contMDiff_claspDisc
      (fun t => Subtype.ext (claspDiscFun_exp t))
      (fun w _ ⟨t, ht⟩ => claspDiscFun_ne_claspAxisCurve w t (congrArg Subtype.val ht).symm)
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact Knot.Link.sphereLinkingNumber_self _ _
  · exact h01
  · rw [Knot.Link.sphereLinkingNumber_symm]
    exact h01
  · exact Knot.Link.sphereLinkingNumber_self _ _

/-! ### The component `1` is not split -/

/-- A radial map of the plane into the closed unit disc that fixes the disc of radius `1 / 2`
pointwise: `W ↦ W / max 1 (|W| + 1 / 2)`. -/
def claspShrink (W : ℂ) : ℂ :=
  W / ((max 1 (‖W‖ + 1 / 2) : ℝ) : ℂ)

/-- The denominator of the radial map is positive. -/
theorem max_one_norm_add_pos (W : ℂ) : 0 < max 1 (‖W‖ + 1 / 2) :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The radial map fixes the points of norm at most `1 / 2`. -/
theorem claspShrink_of_norm_le {W : ℂ} (h : ‖W‖ ≤ 1 / 2) : claspShrink W = W := by
  unfold claspShrink
  rw [max_eq_left (by linarith), Complex.ofReal_one, div_one]

/-- The norm of a value of the radial map. -/
theorem norm_claspShrink (W : ℂ) : ‖claspShrink W‖ = ‖W‖ / max 1 (‖W‖ + 1 / 2) := by
  unfold claspShrink
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (max_one_norm_add_pos W)]

/-- The radial map takes its values in the closed unit disc. -/
theorem norm_claspShrink_le (W : ℂ) : ‖claspShrink W‖ ≤ 1 := by
  rw [norm_claspShrink, div_le_one (max_one_norm_add_pos W)]
  exact le_trans (by linarith) (le_max_right _ _)

/-- The radial map is continuous. -/
theorem continuous_claspShrink : Continuous claspShrink := by
  unfold claspShrink
  exact continuous_id.div (Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_norm.add continuous_const)))
    fun W => Complex.ofReal_ne_zero.2 (max_one_norm_add_pos W).ne'

/-- The radial profile `r ↦ r / max 1 (r + 1 / 2)` is injective on the non-negative reals. -/
theorem eq_of_div_max_eq {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : r / max 1 (r + 1 / 2) = r' / max 1 (r' + 1 / 2)) : r = r' := by
  rcases le_total (r + 1 / 2) 1 with h1 | h1 <;> rcases le_total (r' + 1 / 2) 1 with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, div_one, div_one] at h
    exact h
  · rw [max_eq_left h1, max_eq_right h2, div_one, eq_div_iff (by linarith)] at h
    nlinarith
  · rw [max_eq_right h1, max_eq_left h2, div_one, div_eq_iff (by linarith)] at h
    nlinarith
  · rw [max_eq_right h1, max_eq_right h2, div_eq_div_iff (by linarith) (by linarith)] at h
    nlinarith

/-- The radial map is injective. -/
theorem claspShrink_injective : Function.Injective claspShrink := by
  intro W W' h
  have hn : ‖W‖ = ‖W'‖ :=
    eq_of_div_max_eq (norm_nonneg _) (norm_nonneg _)
      (by rw [← norm_claspShrink, ← norm_claspShrink, h])
  unfold claspShrink at h
  rw [hn] at h
  exact (div_left_inj' (Complex.ofReal_ne_zero.2 (max_one_norm_add_pos W').ne')).1 h

/-- On the unit sphere of `ℂ²` the squared moduli of the two complex coordinates add up to
`1`. -/
theorem norm_zCoord_sq_add_norm_wCoord_sq {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖zCoord p‖ ^ 2 + ‖wCoord p‖ ^ 2 = 1 := by
  have hn : ‖p‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hp, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  change p 0 * p 0 + p 1 * p 1 + (p 2 * p 2 + p 3 * p 3) = 1
  linarith

/-- A point of `ℝ⁴ = ℂ²` is determined by its two complex coordinates. -/
theorem eq_of_zCoord_eq_of_wCoord_eq {p q : EuclideanSpace ℝ (Fin 4)}
    (hz : zCoord p = zCoord q) (hw : wCoord p = wCoord q) : p = q :=
  Knot.euclidean_four_ext_iff.2 ⟨congrArg Complex.re hz, congrArg Complex.im hz,
    congrArg Complex.re hw, congrArg Complex.im hw⟩

/-- A point of the unit sphere of `ℂ²` whose second complex coordinate vanishes lies on the
component `0` of the clasp link. -/
theorem exists_eq_claspAxisCurve {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : wCoord p = 0) :
    ∃ t : ℝ, p = claspAxisCurve t := by
  have hn := norm_zCoord_sq_add_norm_wCoord_sq hp
  rw [h, norm_zero, Complex.sq_norm, Complex.normSq_apply] at hn
  obtain ⟨t, ht0, ht1⟩ := exists_cos_sin_of_sq_add_sq (a := p 0) (b := p 1)
    (by
      have e : (zCoord p).re * (zCoord p).re + (zCoord p).im * (zCoord p).im =
          p 0 * p 0 + p 1 * p 1 := rfl
      rw [e] at hn
      linarith)
  refine ⟨t, eq_of_zCoord_eq_of_wCoord_eq ?_ ?_⟩
  · rw [claspAxisCurve, zCoord_torusPoint]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, one_mul]
      exact ht0
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, one_mul]
      exact ht1
  · rw [claspAxisCurve, wCoord_torusPoint, h, Complex.ofReal_zero, zero_mul]

/-- **The component `1` of the clasp link cannot be split off**: it is not the boundary of an
embedded disc that misses the component `0`, although its linking number with the component `0`
vanishes.  Such a disc would lie in the solid torus `{w ≠ 0}`, whose circle coordinate is the
angle of `w` and whose disc coordinate is `z / |w|`; after a radial compression of the disc
coordinate it would be an embedded ball of the solid torus `S¹ × D²` containing the clasp knot,
and there is none (`Knot.Pattern.not_range_claspCurve_subset_range`). -/
theorem not_exists_disc_claspLink_one :
    ¬ ∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Continuous d ∧
      Set.InjOn d (closedBall 0 1) ∧ (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = claspLink 1 t) ∧
        ∀ t, claspLink 0 t ∉ d '' closedBall 0 1 := by
  rintro ⟨d, hd, hinj, hbd, hmiss⟩
  have hdc : Continuous fun u : closedBall (0 : ℂ) 1 =>
      ((d u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp (hd.comp continuous_subtype_val)
  have hw : ∀ u : closedBall (0 : ℂ) 1, wCoord (d u : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro u h0
    obtain ⟨t, ht⟩ := exists_eq_claspAxisCurve (d u).2 h0
    exact hmiss t ⟨u, u.2, Subtype.ext ht⟩
  have hwn : ∀ u : closedBall (0 : ℂ) 1,
      ((‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ : ℝ) : ℂ) ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw u))
  -- the coordinates of the solid torus along the disc
  let ζ : closedBall (0 : ℂ) 1 → ℂ := fun u =>
    wCoord (d u : EuclideanSpace ℝ (Fin 4)) / (‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ : ℂ)
  let W : closedBall (0 : ℂ) 1 → ℂ := fun u =>
    zCoord (d u : EuclideanSpace ℝ (Fin 4)) / (‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ : ℂ)
  have hζc : Continuous ζ :=
    (Knot.SphereTube.differentiable_wCoord.continuous.comp hdc).div
      (Complex.continuous_ofReal.comp
        (continuous_norm.comp (Knot.SphereTube.differentiable_wCoord.continuous.comp hdc))) hwn
  have hWc : Continuous W :=
    (Knot.SphereTube.differentiable_zCoord.continuous.comp hdc).div
      (Complex.continuous_ofReal.comp
        (continuous_norm.comp (Knot.SphereTube.differentiable_wCoord.continuous.comp hdc))) hwn
  have hζ : ∀ u, ζ u ∈ Submonoid.unitSphere ℂ := by
    intro u
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    simp only [ζ]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw u))]
  have hWs : ∀ u, claspShrink (W u) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (norm_claspShrink_le _)
  let b : closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun u =>
    (⟨ζ u, hζ u⟩, ⟨claspShrink (W u), hWs u⟩)
  have hbc : Continuous b :=
    (hζc.subtype_mk _).prodMk ((continuous_claspShrink.comp hWc).subtype_mk _)
  have hbi : Function.Injective b := by
    intro u u' h
    have h1 : ζ u = ζ u' := congrArg (fun q : Circle × closedBall (0 : ℂ) 1 => (q.1 : ℂ)) h
    have h2 : W u = W u' :=
      claspShrink_injective (congrArg (fun q : Circle × closedBall (0 : ℂ) 1 => (q.2 : ℂ)) h)
    have hc := norm_pos_iff.2 (hw u)
    have hc' := norm_pos_iff.2 (hw u')
    have hz : zCoord (d u : EuclideanSpace ℝ (Fin 4)) =
        (‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ : ℂ) * W u := by
      simp only [W]
      rw [mul_div_cancel₀ _ (hwn u)]
    have hz' : zCoord (d u' : EuclideanSpace ℝ (Fin 4)) =
        (‖wCoord (d u' : EuclideanSpace ℝ (Fin 4))‖ : ℂ) * W u := by
      rw [h2]
      simp only [W]
      rw [mul_div_cancel₀ _ (hwn u')]
    have hs := norm_zCoord_sq_add_norm_wCoord_sq (d u).2
    have hs' := norm_zCoord_sq_add_norm_wCoord_sq (d u').2
    rw [hz, norm_mul, Complex.norm_real, norm_norm] at hs
    rw [hz', norm_mul, Complex.norm_real, norm_norm] at hs'
    have hcc : ‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ =
        ‖wCoord (d u' : EuclideanSpace ℝ (Fin 4))‖ := by
      have h3 : ‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
          ‖wCoord (d u' : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
        have h4 : (0 : ℝ) < ‖W u‖ ^ 2 + 1 := by positivity
        have h5 : (‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ ^ 2 -
            ‖wCoord (d u' : EuclideanSpace ℝ (Fin 4))‖ ^ 2) * (‖W u‖ ^ 2 + 1) = 0 := by
          linear_combination hs - hs'
        rcases mul_eq_zero.1 h5 with h6 | h6
        · linarith
        · linarith
      exact (sq_eq_sq₀ hc.le hc'.le).1 h3
    have hwe : wCoord (d u : EuclideanSpace ℝ (Fin 4)) =
        wCoord (d u' : EuclideanSpace ℝ (Fin 4)) := by
      have h3 : wCoord (d u : EuclideanSpace ℝ (Fin 4)) =
          (‖wCoord (d u : EuclideanSpace ℝ (Fin 4))‖ : ℂ) * ζ u := by
        simp only [ζ]
        rw [mul_div_cancel₀ _ (hwn u)]
      have h3' : wCoord (d u' : EuclideanSpace ℝ (Fin 4)) =
          (‖wCoord (d u' : EuclideanSpace ℝ (Fin 4))‖ : ℂ) * ζ u' := by
        simp only [ζ]
        rw [mul_div_cancel₀ _ (hwn u')]
      rw [h3, h3', hcc, h1]
    have hze : zCoord (d u : EuclideanSpace ℝ (Fin 4)) =
        zCoord (d u' : EuclideanSpace ℝ (Fin 4)) := by
      rw [hz, hz', hcc]
    exact Subtype.ext (hinj u.2 u'.2 (Subtype.ext (eq_of_zCoord_eq_of_wCoord_eq hze hwe)))
  refine Knot.Pattern.not_range_claspCurve_subset_range
    (hbc.isClosedEmbedding hbi).isEmbedding ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hu : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have hdu : ((d (Complex.exp (t * Complex.I)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = claspKnotCurve t := by
    rw [hbd t, coe_claspLink_one]
  have hρ := claspRadius_pos (sin t)
  have hρc : ((claspRadius (sin t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hnw : ‖wCoord (claspKnotCurve t)‖ = claspRadius (sin t) := by
    rw [wCoord_claspKnotCurve, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
  refine ⟨⟨_, hu⟩, Prod.ext (Circle.ext ?_) (Subtype.ext ?_)⟩
  · change ζ ⟨_, hu⟩ = _
    simp only [ζ]
    rw [hdu, hnw, wCoord_claspKnotCurve, mul_div_cancel_left₀ _ hρc]
  · change claspShrink (W ⟨_, hu⟩) = _
    simp only [W]
    rw [hdu, hnw, zCoord_claspKnotCurve, mul_div_cancel_left₀ _ hρc]
    refine claspShrink_of_norm_le ?_
    rw [coe_claspCurve_exp_snd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := neg_one_le_sin t
    have h2 := sin_le_one t
    constructor <;> linarith

end Kirby

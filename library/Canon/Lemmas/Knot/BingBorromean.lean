/-
The Bing double of the Hopf link in the 3-sphere is the Borromean rings: an explicit isotopy.
-/
import Canon.Knot.BingDouble
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereRayFamily
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.BorromeanRings
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.SplitExamples

/-!
# The Bing double of the Hopf link is the Borromean rings

The complex Hopf link of the 3-sphere has an untwisted tube `Kirby.hopfTube 0` whose first solid
torus is, up to positive multiples in `ℝ⁴`, the set of points `(cos θ, sin θ, ζ)` with `ζ` in the
disc of radius `√2`.  The Bing pattern in this solid torus, together with the second component
of the Hopf link, is carried to the Borromean rings `Knot.borromeanRings` by an isotopy that is
given in three explicit steps, each a family of curves of `ℝ⁴` that avoids the origin and is
projected radially to the sphere (`Knot.Link.exists_isotopic_of_rayFamily`):

* the first stage rescales the discs of the solid torus, so that the two pattern curves become
  the curves `(cos (2π/3 · sin s), sin (2π/3 · sin s), cos s, 0)` and its rotated copy, up to
  positive factors;
* the second stage moves the three curves along the rays of `ℝ⁴` to the three ellipses of the
  Borromean rings as seen from the origin of `ℝ⁴` through the stereographic projection;
* a rotation of the coordinate planes of `ℝ⁴` then matches the coordinates.

The last section carries the Hopf link of `ℝ³`, seen in the 3-sphere, to the complex Hopf link.

## Main results

* `Knot.BingBorromean.isotopic_reindex_borromeanRings`: every link of the 3-sphere whose
  components are the two Bing pattern curves in the first solid torus of `Kirby.hopfTube 0` and
  the second component of the complex Hopf link is isotopic to the Borromean rings with their
  components renumbered.
* `Knot.BingBorromean.isotopic_toSphere_hopfLink`: the Hopf link of `ℝ³`, seen in the 3-sphere,
  is isotopic to the complex Hopf link with its second component reversed.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot

namespace BingBorromean

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `r` around the origin multiplies
`w` by `r / √(1 + |w|²)`. -/
theorem univBall_zero_apply {r : ℝ} (hr : 0 < r) (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) r w = ((r / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) r w =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) r hr)
        (OpenPartialHomeomorph.univUnitBall w) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos hr]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [vadd_eq_add, add_zero, Complex.real_smul]
  push_cast
  ring

/-- The point of `ℝ⁴` at the coordinates `(θ, w)` of the first solid torus of the untwisted tube
of the complex Hopf link is a positive multiple of `(cos θ, sin θ, Re ζ, Im ζ)` with
`ζ = √2 w / √(1 + |w|²)`. -/
theorem exists_coe_hopfTube_zero (θ : ℝ) (w : ℂ) :
    ∃ c : ℝ, 0 < c ∧ ((Kirby.hopfTube 0 0 (θ, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        c • !₂[cos θ, sin θ, √2 / √(1 + ‖w‖ ^ 2) * w.re, √2 / √(1 + ‖w‖ ^ 2) * w.im] := by
  refine ⟨(SphereTube.rho (θ, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w))⁻¹,
    inv_pos.2 (SphereTube.rho_pos _), ?_⟩
  change Kirby.hopfTubeFun 0 0 (θ, w) = _
  rw [Kirby.hopfTubeFun_zero, SphereTube.tubeFun]
  congr 1
  have h2 : (0 : ℝ) < √2 := by positivity
  simp only [SphereTube.twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul,
    univBall_zero_apply h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

/-! ### Elementary facts -/

/-- The cosine and the sine of a number do not both vanish. -/
theorem cos_sin_ne_zero (x : ℝ) : ¬ (cos x = 0 ∧ sin x = 0) := by
  rintro ⟨hc, hs⟩
  have h := sin_sq_add_cos_sq x
  rw [hc, hs] at h
  norm_num at h

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - u) * a + u * b := by
  obtain ⟨h0, h1⟩ := hu
  rcases h0.eq_or_lt with rfl | h0'
  · simpa using ha
  · have h2 : 0 ≤ (1 - u) * a := mul_nonneg (by linarith) ha.le
    have h3 : 0 < u * b := mul_pos h0' hb
    linarith

/-- Two points `a (sin s, cos s)` and `b (sin t, cos t)` of the plane with `a, b > 0` are equal
only if `s` and `t` differ by a multiple of `2π`. -/
theorem exists_int_of_mul_sin_cos {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : a * sin s = b * sin t) (h2 : a * cos s = b * cos t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hab : a ^ 2 = b ^ 2 := by
    have e1 : a ^ 2 = (a * sin s) ^ 2 + (a * cos s) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hs, mul_one]
    have e2 : b ^ 2 = (b * sin t) ^ 2 + (b * cos t) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, ht, mul_one]
    rw [e1, e2, h1, h2]
  have hab' : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  subst hab'
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ ha.ne' h2)
    (mul_left_cancel₀ ha.ne' h1)

/-- The cosine of `2π / 3` times a sine of modulus `1` is `-1 / 2`. -/
theorem cos_two_pi_div_three_mul_sin {s : ℝ} (h : cos s = 0) :
    cos (2 * π / 3 * sin s) = -1 / 2 := by
  have h1 := sin_sq_add_cos_sq s
  rw [h] at h1
  have h2 : sin s = 1 ∨ sin s = -1 := by
    have : (sin s - 1) * (sin s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h3 : cos (2 * π / 3) = -1 / 2 := by
    have e : 2 * π / 3 = π - π / 3 := by ring
    rw [e, cos_pi_sub, cos_pi_div_three]
    norm_num
  rcases h2 with h2 | h2
  · rw [h2, mul_one, h3]
  · rw [h2, mul_neg, mul_one, cos_neg, h3]

/-- A curve in `ℝ⁴` with smooth coordinates is smooth. -/
theorem contDiff_vec {f₀ f₁ f₂ f₃ : ℝ × ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ fun p => (!₂[f₀ p, f₁ p, f₂ p, f₃ p] : EuclideanSpace ℝ (Fin 4)) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-! ### The quotient `sin (2π x / 3) / x` -/

/-- The quotient `sin (2π x / 3) / x`, continued by its limit `2π / 3` at the origin: the mean
value of the derivative of `y ↦ sin (2π y / 3)` between `0` and `x`. -/
def slope (x : ℝ) : ℝ := SmoothDivision.hadamard (fun y => sin (2 * π / 3 * y)) 0 x

/-- The function `y ↦ sin (2π y / 3)` is smooth. -/
theorem contDiff_sin_mul : ContDiff ℝ ∞ fun y : ℝ => sin (2 * π / 3 * y) :=
  contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The quotient is smooth. -/
theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  SmoothDivision.contDiff_hadamard contDiff_sin_mul 0

/-- The quotient multiplied by `x` is `sin (2π x / 3)`. -/
theorem mul_slope (x : ℝ) : x * slope x = sin (2 * π / 3 * x) := by
  have h := SmoothDivision.sub_mul_hadamard contDiff_sin_mul 0 x
  simpa [slope] using h

/-- The quotient is positive on `[-1, 1]`. -/
theorem slope_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < slope x := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hm := mul_slope x
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 : sin (2 * π / 3 * x) < 0 := by
      apply sin_neg_of_neg_of_neg_pi_lt
      · nlinarith [pi_pos]
      · nlinarith [pi_pos]
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  · rw [slope, SmoothDivision.hadamard_self, (hasDerivAt_sin_mul (2 * π / 3) 0).deriv]
    simp only [mul_zero, cos_zero, mul_one]
    positivity
  · have h1 : 0 < sin (2 * π / 3 * x) := by
      apply sin_pos_of_pos_of_lt_pi
      · positivity
      · nlinarith [pi_pos]
    by_contra hn
    rw [not_lt] at hn
    nlinarith

/-- The quotient at a sine is positive. -/
theorem slope_sin_pos (s : ℝ) : 0 < slope (sin s) := slope_pos (abs_sin_le_one s)

/-- The sine of `2π / 3` times a sine. -/
theorem sin_mul_slope (s : ℝ) : sin s * slope (sin s) = sin (2 * π / 3 * sin s) :=
  mul_slope (sin s)

/-! ### The first stage: the discs are rescaled -/

/-- The factor of the disc coordinate along the first stage, as a function of the parameter
`u` and of `x = sin s`: it goes from the factor `√2 / (2 √(1 + cos² s / 4))` of the tube to
the quotient `sin (2π x / 3) / x`. -/
def factorA (u x : ℝ) : ℝ := (1 - u) * (√2 / 2 / √(1 + (1 - x ^ 2) / 4)) + u * slope x

/-- The quantity under the square root is positive. -/
theorem one_add_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < 1 + (1 - x ^ 2) / 4 := by
  have h := sq_le_one_iff_abs_le_one x |>.2 hx
  linarith

/-- The factor is positive for `u` in `[0, 1]` and `x` in `[-1, 1]`. -/
theorem factorA_pos {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : |x| ≤ 1) : 0 < factorA u x := by
  refine convex_pos ?_ (slope_pos hx) hu
  have h := sqrt_pos.2 (one_add_pos hx)
  positivity

/-- The factor is jointly smooth where `|x| ≤ 1`; composed with the sine it is smooth. -/
theorem contDiff_factorA_sin : ContDiff ℝ ∞ fun p : ℝ × ℝ => factorA p.1 (sin p.2) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => √(1 + (1 - sin p.2 ^ 2) / 4) :=
    ContDiff.sqrt (contDiff_const.add ((contDiff_const.sub (hs.pow 2)).div_const 4))
      fun p => (one_add_pos (abs_sin_le_one p.2)).ne'
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => √2 / 2 / √(1 + (1 - sin p.2 ^ 2) / 4) :=
    contDiff_const.div h1 fun p => (sqrt_pos.2 (one_add_pos (abs_sin_le_one p.2))).ne'
  exact ((contDiff_const.sub contDiff_fst).mul h2).add
    (contDiff_fst.mul (contDiff_slope.comp hs))

/-- The three curves of the first stage, in `ℝ⁴`, before normalisation.  The curves `0` and `2`
are the images `(cos θ, sin θ, ζ, 0)` and `(-cos θ, -sin θ, 0, ζ)` of the two curves of the Bing
pattern, with `θ = (2π/3) sin s` and the disc coordinate `ζ = cos s` times the factor
`factorA u (sin s)`; the curve `1` is the great circle `(0, 0, cos t, sin t)`. -/
def stageA (u : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 4)
  | 0 => fun s => !₂[cos (2 * π / 3 * sin s), sin (2 * π / 3 * sin s),
      cos s * factorA u (sin s), 0]
  | 1 => fun t => !₂[0, 0, cos t, sin t]
  | 2 => fun s => !₂[-cos (2 * π / 3 * sin s), -sin (2 * π / 3 * sin s), 0,
      cos s * factorA u (sin s)]

/-- The curves of the first stage are jointly smooth. -/
theorem contDiff_stageA (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × ℝ => stageA p.1 i p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π / 3 * sin p.2 := contDiff_const.mul hs
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 * factorA p.1 (sin p.2) :=
    hc.mul contDiff_factorA_sin
  fin_cases i
  · exact contDiff_vec (contDiff_cos.comp hθ) (contDiff_sin.comp hθ) hd contDiff_const
  · exact contDiff_vec contDiff_const contDiff_const hc hs
  · exact contDiff_vec (contDiff_cos.comp hθ).neg (contDiff_sin.comp hθ).neg contDiff_const hd

/-- The curves of the first stage avoid the origin. -/
theorem stageA_ne_zero (u : ℝ) (i : Fin 3) (t : ℝ) : stageA u i t ≠ 0 := by
  intro h
  have hk : ∀ k, stageA u i t k = 0 := fun k => by rw [h]; rfl
  match i with
  | 0 => exact cos_sin_ne_zero (2 * π / 3 * sin t) ⟨hk 0, hk 1⟩
  | 1 => exact cos_sin_ne_zero t ⟨hk 2, hk 3⟩
  | 2 => exact cos_sin_ne_zero (2 * π / 3 * sin t) ⟨neg_eq_zero.1 (hk 0), neg_eq_zero.1 (hk 1)⟩

/-- The curves of the first stage are closed. -/
theorem stageA_periodic (u : ℝ) (i : Fin 3) : Function.Periodic (stageA u i) (2 * π) := by
  intro t
  match i with
  | 0 => simp only [stageA, sin_add_two_pi, cos_add_two_pi]
  | 1 => simp only [stageA, sin_add_two_pi, cos_add_two_pi]
  | 2 => simp only [stageA, sin_add_two_pi, cos_add_two_pi]

/-- The velocity of the circle coordinate `(cos θ, sin θ)`, `θ = (2π/3) sin s`, of the pattern
is a multiple of the position only where `cos s = 0`, and the multiple is then zero. -/
theorem pattern_vel {t μ : ℝ}
    (h0 : -sin (2 * π / 3 * sin t) * (2 * π / 3 * cos t) = μ * cos (2 * π / 3 * sin t))
    (h1 : cos (2 * π / 3 * sin t) * (2 * π / 3 * cos t) = μ * sin (2 * π / 3 * sin t)) :
    μ = 0 ∧ cos t = 0 := by
  have e := sin_sq_add_cos_sq (2 * π / 3 * sin t)
  have hμ : μ = 0 := by
    have h : μ * (sin (2 * π / 3 * sin t) ^ 2 + cos (2 * π / 3 * sin t) ^ 2) = 0 := by
      linear_combination (-cos (2 * π / 3 * sin t)) * h0 + (-sin (2 * π / 3 * sin t)) * h1
    rwa [e, mul_one] at h
  subst hμ
  refine ⟨rfl, ?_⟩
  have h : 2 * π / 3 * cos t *
      (sin (2 * π / 3 * sin t) ^ 2 + cos (2 * π / 3 * sin t) ^ 2) = 0 := by
    linear_combination (-sin (2 * π / 3 * sin t)) * h0 + cos (2 * π / 3 * sin t) * h1
  rw [e, mul_one] at h
  have hp : 2 * π / 3 ≠ 0 := by positivity
  exact (mul_eq_zero.1 h).resolve_left hp

/-- The derivative of the circle coordinate of the pattern. -/
theorem hasDerivAt_angle (t : ℝ) :
    HasDerivAt (fun τ : ℝ => 2 * π / 3 * sin τ) (2 * π / 3 * cos t) t :=
  (hasDerivAt_sin t).const_mul _

/-- The derivative of the disc coordinate along the first stage, where `cos t = 0`. -/
theorem deriv_disc_of_cos_eq_zero (u : ℝ) {t : ℝ} (h : cos t = 0) :
    deriv (fun τ => cos τ * factorA u (sin τ)) t = -sin t * factorA u (sin t) := by
  have hF : ContDiff ℝ ∞ fun τ : ℝ => factorA u (sin τ) :=
    contDiff_factorA_sin.comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (fun τ => cos τ * factorA u (sin τ))
      (-sin t * factorA u (sin t) + cos t * deriv (fun τ => factorA u (sin τ)) t) t :=
    (hasDerivAt_cos t).mul (hF.differentiable (by simp) t).hasDerivAt
  rw [hd.deriv, h, zero_mul, add_zero]

/-- No curve of the first stage has a velocity that is a multiple of the position. -/
theorem stageA_vel {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (t μ : ℝ) :
    ∃ k, deriv (fun τ => stageA u i τ k) t ≠ μ * stageA u i t k := by
  by_contra hcon
  rw [not_exists] at hcon
  have hk : ∀ k, deriv (fun τ => stageA u i τ k) t = μ * stageA u i t k := fun k =>
    not_not.1 (hcon k)
  have d0 : HasDerivAt (fun τ => cos (2 * π / 3 * sin τ))
      (-sin (2 * π / 3 * sin t) * (2 * π / 3 * cos t)) t :=
    (hasDerivAt_cos _).comp t (hasDerivAt_angle t)
  have d1 : HasDerivAt (fun τ => sin (2 * π / 3 * sin τ))
      (cos (2 * π / 3 * sin t) * (2 * π / 3 * cos t)) t :=
    (hasDerivAt_sin _).comp t (hasDerivAt_angle t)
  have hF := factorA_pos hu (abs_sin_le_one t)
  match i with
  | 0 =>
    have h0 : -sin (2 * π / 3 * sin t) * (2 * π / 3 * cos t) = μ * cos (2 * π / 3 * sin t) :=
      d0.deriv.symm.trans (hk 0)
    have h1 : cos (2 * π / 3 * sin t) * (2 * π / 3 * cos t) = μ * sin (2 * π / 3 * sin t) :=
      d1.deriv.symm.trans (hk 1)
    obtain ⟨rfl, hc⟩ := pattern_vel h0 h1
    have h2 : -sin t * factorA u (sin t) = 0 * (cos t * factorA u (sin t)) :=
      (deriv_disc_of_cos_eq_zero u hc).symm.trans (hk 2)
    rw [zero_mul] at h2
    have hs : sin t = 0 := neg_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hF.ne')
    exact cos_sin_ne_zero t ⟨hc, hs⟩
  | 1 =>
    have h2 : -sin t = μ * cos t := (hasDerivAt_cos t).deriv.symm.trans (hk 2)
    have h3 : cos t = μ * sin t := (hasDerivAt_sin t).deriv.symm.trans (hk 3)
    have hs : sin t = 0 := by
      have h : sin t * (1 + μ ^ 2) = 0 := by linear_combination (-1 : ℝ) * h2 + (-μ) * h3
      exact (mul_eq_zero.1 h).resolve_right (by positivity)
    rw [hs, mul_zero] at h3
    exact cos_sin_ne_zero t ⟨h3, hs⟩
  | 2 =>
    have h0 : -(-sin (2 * π / 3 * sin t) * (2 * π / 3 * cos t)) =
        μ * -cos (2 * π / 3 * sin t) := d0.neg.deriv.symm.trans (hk 0)
    have h1 : -(cos (2 * π / 3 * sin t) * (2 * π / 3 * cos t)) =
        μ * -sin (2 * π / 3 * sin t) := d1.neg.deriv.symm.trans (hk 1)
    obtain ⟨rfl, hc⟩ := pattern_vel (t := t) (μ := μ) (by linarith) (by linarith)
    have h2 : -sin t * factorA u (sin t) = 0 * (cos t * factorA u (sin t)) :=
      (deriv_disc_of_cos_eq_zero u hc).symm.trans (hk 3)
    rw [zero_mul] at h2
    have hs : sin t = 0 := neg_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hF.ne')
    exact cos_sin_ne_zero t ⟨hc, hs⟩

/-- Two points of the pattern whose circle coordinates `(cos θ, sin θ)` and whose disc
coordinates differ by the same positive factor have parameters that differ by a multiple of
`2π`. -/
theorem pattern_inj {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {s t c : ℝ} (hc : 0 < c)
    (h0 : cos (2 * π / 3 * sin s) = c * cos (2 * π / 3 * sin t))
    (h1 : sin (2 * π / 3 * sin s) = c * sin (2 * π / 3 * sin t))
    (h2 : cos s * factorA u (sin s) = c * (cos t * factorA u (sin t))) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hc1 : c = 1 := by
    have e1 := sin_sq_add_cos_sq (2 * π / 3 * sin s)
    have e2 := sin_sq_add_cos_sq (2 * π / 3 * sin t)
    rw [h0, h1] at e1
    have h : c ^ 2 = 1 := by nlinarith
    nlinarith
  subst hc1
  rw [one_mul] at h0 h1 h2
  obtain ⟨m, hm⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1
  have hd : sin s - sin t = 3 * (m : ℝ) := by
    have h : 2 * π / 3 * (sin s - sin t - 3 * (m : ℝ)) = 0 := by linear_combination hm
    have hp : 2 * π / 3 ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 h).resolve_left hp]
  have hm0 : m = 0 := by
    have h3 : (m : ℝ) < 1 := by linarith [sin_le_one s, neg_one_le_sin t]
    have h4 : (-1 : ℝ) < m := by linarith [sin_le_one t, neg_one_le_sin s]
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  have hss : sin s = sin t := by
    rw [hm0] at hd
    simp only [Int.cast_zero, mul_zero] at hd
    linarith
  have hcc : cos s = cos t := by
    rw [hss] at h2
    exact mul_right_cancel₀ (factorA_pos hu (abs_sin_le_one t)).ne' h2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcc hss

/-- A curve of the first stage meets each ray from the origin at most once. -/
theorem stageA_self {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (s t c : ℝ) (hc : 0 < c)
    (h : stageA u i s = c • stageA u i t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hk : ∀ k, stageA u i s k = c * stageA u i t k := fun k => by rw [h]; rfl
  match i with
  | 0 => exact pattern_inj hu hc (hk 0) (hk 1) (hk 2)
  | 1 =>
    have h2 : cos s = c * cos t := hk 2
    have h3 : sin s = c * sin t := hk 3
    exact exists_int_of_mul_sin_cos one_pos hc (by rw [one_mul]; exact h3)
      (by rw [one_mul]; exact h2)
  | 2 =>
    have h0 : -cos (2 * π / 3 * sin s) = c * -cos (2 * π / 3 * sin t) := hk 0
    have h1 : -sin (2 * π / 3 * sin s) = c * -sin (2 * π / 3 * sin t) := hk 1
    exact pattern_inj hu hc (by linarith) (by linarith) (hk 3)

/-- Two different curves of the first stage do not meet the same ray from the origin. -/
theorem stageA_disj {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 3) (hij : i < j)
    (s t c : ℝ) (hc : 0 < c) : stageA u i s ≠ c • stageA u j t := by
  intro h
  have hk : ∀ k, stageA u i s k = c * stageA u j t k := fun k => by rw [h]; rfl
  have hFs := factorA_pos hu (abs_sin_le_one s)
  have hFt := factorA_pos hu (abs_sin_le_one t)
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  · have h0 : cos (2 * π / 3 * sin s) = c * 0 := hk 0
    have h1 : sin (2 * π / 3 * sin s) = c * 0 := hk 1
    rw [mul_zero] at h0 h1
    exact cos_sin_ne_zero _ ⟨h0, h1⟩
  · have h0 : cos (2 * π / 3 * sin s) = c * -cos (2 * π / 3 * sin t) := hk 0
    have h2 : cos s * factorA u (sin s) = c * 0 := hk 2
    have h3 : (0 : ℝ) = c * (cos t * factorA u (sin t)) := hk 3
    rw [mul_zero] at h2
    have hs : cos s = 0 := (mul_eq_zero.1 h2).resolve_right hFs.ne'
    have ht : cos t = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hc.ne')).resolve_right hFt.ne'
    rw [cos_two_pi_div_three_mul_sin hs, cos_two_pi_div_three_mul_sin ht] at h0
    linarith
  · have h0 : (0 : ℝ) = c * -cos (2 * π / 3 * sin t) := hk 0
    have h1 : (0 : ℝ) = c * -sin (2 * π / 3 * sin t) := hk 1
    have h0' := (mul_eq_zero.1 h0.symm).resolve_left hc.ne'
    have h1' := (mul_eq_zero.1 h1.symm).resolve_left hc.ne'
    exact cos_sin_ne_zero _ ⟨neg_eq_zero.1 h0', neg_eq_zero.1 h1'⟩

/-- The curve `0` of the Bing pattern. -/
theorem bingPattern_zero (s : ℝ) : bingPattern 0 s = (2 * π / 3 * sin s, ⟨cos s / 2, 0⟩) :=
  if_pos rfl

/-- The curve `1` of the Bing pattern. -/
theorem bingPattern_one (s : ℝ) : bingPattern 1 s = (π + 2 * π / 3 * sin s, ⟨0, cos s / 2⟩) :=
  if_neg (by decide)

/-- The factor of the disc coordinate of the tube at the points of the Bing pattern. -/
theorem tube_factor (s : ℝ) {w : ℂ} (hw : ‖w‖ ^ 2 = (cos s / 2) ^ 2) :
    √2 / √(1 + ‖w‖ ^ 2) * (cos s / 2) = cos s * factorA 0 (sin s) := by
  have h : (cos s / 2) ^ 2 = (1 - sin s ^ 2) / 4 := by
    rw [div_pow, cos_sq']
    norm_num
  rw [hw, h, factorA]
  ring

/-- **The first stage.**  A link of the 3-sphere whose components are the images of the two
curves of the Bing pattern under the first solid torus of the untwisted tube of the complex Hopf
link, with the second great circle between them, is isotopic to the link that is the radial
projection of the curves `stageA 1`. -/
theorem exists_isotopic_stageA (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ s, D 0 s = Kirby.hopfTube 0 0 (bingPattern 0 s))
    (h₁ : ∀ s, D 1 s = Kirby.complexHopf 1 s)
    (h₂ : ∀ s, D 2 s = Kirby.hopfTube 0 0 (bingPattern 1 s)) :
    ∃ E : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (∀ i t, (E i t : EuclideanSpace ℝ (Fin 4)) = ‖stageA 1 i t‖⁻¹ • stageA 1 i t) ∧
        D.IsotopicB E := by
  refine Link.exists_isotopic_of_rayFamily D stageA contDiff_stageA
    (fun u _ => stageA_ne_zero u) (fun u _ => stageA_periodic u) (fun u hu => stageA_vel hu)
    (fun u hu => stageA_self hu) (fun u hu => stageA_disj hu) fun i t => ?_
  match i with
  | 0 =>
    obtain ⟨c, hc, e⟩ := exists_coe_hopfTube_zero (bingPattern 0 t).1 (bingPattern 0 t).2
    refine ⟨c, hc, ?_⟩
    rw [h₀, e, bingPattern_zero]
    have hw : ‖(⟨cos t / 2, 0⟩ : ℂ)‖ ^ 2 = (cos t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    show c • !₂[cos (2 * π / 3 * sin t), sin (2 * π / 3 * sin t),
      √2 / √(1 + ‖(⟨cos t / 2, 0⟩ : ℂ)‖ ^ 2) * (cos t / 2),
      √2 / √(1 + ‖(⟨cos t / 2, 0⟩ : ℂ)‖ ^ 2) * 0] = c • !₂[cos (2 * π / 3 * sin t),
      sin (2 * π / 3 * sin t), cos t * factorA 0 (sin t), 0]
    rw [tube_factor t hw, mul_zero]
  | 1 =>
    refine ⟨1, one_pos, ?_⟩
    rw [h₁, Kirby.coe_complexHopf_one, one_smul]
    rfl
  | 2 =>
    obtain ⟨c, hc, e⟩ := exists_coe_hopfTube_zero (bingPattern 1 t).1 (bingPattern 1 t).2
    refine ⟨c, hc, ?_⟩
    rw [h₂, e, bingPattern_one]
    have hw : ‖(⟨0, cos t / 2⟩ : ℂ)‖ ^ 2 = (cos t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    show c • !₂[cos (π + 2 * π / 3 * sin t), sin (π + 2 * π / 3 * sin t),
      √2 / √(1 + ‖(⟨0, cos t / 2⟩ : ℂ)‖ ^ 2) * 0,
      √2 / √(1 + ‖(⟨0, cos t / 2⟩ : ℂ)‖ ^ 2) * (cos t / 2)] = c • !₂[-cos (2 * π / 3 * sin t),
      -sin (2 * π / 3 * sin t), 0, cos t * factorA 0 (sin t)]
    rw [tube_factor t hw, mul_zero, add_comm π, cos_add_pi, sin_add_pi]

/-! ### The second stage: the heights are moved -/

/-- The radius is periodic. -/
theorem borromeanRadius_add_two_pi (θ : ℝ) :
    borromeanRadius (θ + 2 * π) = borromeanRadius θ :=
  borromeanRadius_eq_of_height_eq (borromeanHeight_add_two_pi θ)

/-- The three curves of the second stage, in `ℝ⁴`, before normalisation.  Each of them is a
closed curve around the axis of the first coordinate in a great sphere: the curve `0` in
`x₃ = 0`, the curve `1` in `x₁ = 0` and the curve `2` in `x₂ = 0`.  At `u = 0` they are the curves
at the end of the first stage; at `u = 1` they are the three curves of the Borromean rings with
the coordinates renamed. -/
def stageB (u : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 4)
  | 0 => fun s => !₂[(1 - u) * cos (2 * π / 3 * sin s) + u * borromeanHeight (s + π / 2),
      ((1 - u) * slope (sin s) + u * borromeanRadius (s + π / 2)) * sin s,
      ((1 - u) * slope (sin s) + u * borromeanRadius (s + π / 2)) * cos s, 0]
  | 1 => fun t => !₂[u * borromeanHeight t, 0, ((1 - u) * 1 + u * borromeanRadius t) * cos t,
      ((1 - u) * 1 + u * borromeanRadius t) * sin t]
  | 2 => fun s => !₂[(1 - u) * -cos (2 * π / 3 * sin s) + u * borromeanHeight s,
      -(((1 - u) * slope (sin s) + u * borromeanRadius s) * sin s), 0,
      ((1 - u) * slope (sin s) + u * borromeanRadius s) * cos s]

/-- The curves of the second stage are jointly smooth. -/
theorem contDiff_stageB (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × ℝ => stageB p.1 i p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (2 * π / 3 * sin p.2) :=
    contDiff_cos.comp (contDiff_const.mul hs)
  have hsl : ContDiff ℝ ∞ fun p : ℝ × ℝ => slope (sin p.2) := contDiff_slope.comp hs
  have hsh : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + π / 2 := contDiff_snd.add contDiff_const
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => borromeanHeight p.2 :=
    contDiff_borromeanHeight.comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => borromeanRadius p.2 :=
    contDiff_borromeanRadius.comp contDiff_snd
  have hh' : ContDiff ℝ ∞ fun p : ℝ × ℝ => borromeanHeight (p.2 + π / 2) :=
    contDiff_borromeanHeight.comp hsh
  have hr' : ContDiff ℝ ∞ fun p : ℝ × ℝ => borromeanRadius (p.2 + π / 2) :=
    contDiff_borromeanRadius.comp hsh
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * slope (sin p.2) + p.1 * borromeanRadius (p.2 + π / 2) :=
    (hu.mul hsl).add (contDiff_fst.mul hr')
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * 1 + p.1 * borromeanRadius p.2 :=
    (hu.mul contDiff_const).add (contDiff_fst.mul hr)
  have hm' : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * slope (sin p.2) + p.1 * borromeanRadius p.2 :=
    (hu.mul hsl).add (contDiff_fst.mul hr)
  fin_cases i
  · exact contDiff_vec ((hu.mul hθ).add (contDiff_fst.mul hh')) (hm.mul hs) (hm.mul hc)
      contDiff_const
  · exact contDiff_vec (contDiff_fst.mul hh) contDiff_const (hn.mul hc) (hn.mul hs)
  · exact contDiff_vec ((hu.mul hθ.neg).add (contDiff_fst.mul hh)) (hm'.mul hs).neg
      contDiff_const (hm'.mul hc)

/-- The radial factors of the second stage are positive. -/
theorem factorB_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (s θ : ℝ) :
    0 < (1 - u) * slope (sin s) + u * borromeanRadius θ :=
  convex_pos (slope_sin_pos s) (borromeanRadius_pos θ) hu

/-- The radial factor of the middle curve of the second stage is positive. -/
theorem factorB_one_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (1 - u) * 1 + u * borromeanRadius t :=
  convex_pos one_pos (borromeanRadius_pos t) hu

/-- The curves of the second stage avoid the origin. -/
theorem stageB_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (t : ℝ) :
    stageB u i t ≠ 0 := by
  intro h
  have hk : ∀ k, stageB u i t k = 0 := fun k => by rw [h]; rfl
  match i with
  | 0 =>
    have h1 : ((1 - u) * slope (sin t) + u * borromeanRadius (t + π / 2)) * sin t = 0 := hk 1
    have h2 : ((1 - u) * slope (sin t) + u * borromeanRadius (t + π / 2)) * cos t = 0 := hk 2
    exact cos_sin_ne_zero t ⟨(mul_eq_zero.1 h2).resolve_left (factorB_pos hu t _).ne',
      (mul_eq_zero.1 h1).resolve_left (factorB_pos hu t _).ne'⟩
  | 1 =>
    have h2 : ((1 - u) * 1 + u * borromeanRadius t) * cos t = 0 := hk 2
    have h3 : ((1 - u) * 1 + u * borromeanRadius t) * sin t = 0 := hk 3
    exact cos_sin_ne_zero t ⟨(mul_eq_zero.1 h2).resolve_left (factorB_one_pos hu t).ne',
      (mul_eq_zero.1 h3).resolve_left (factorB_one_pos hu t).ne'⟩
  | 2 =>
    have h1 : -(((1 - u) * slope (sin t) + u * borromeanRadius t) * sin t) = 0 := hk 1
    have h3 : ((1 - u) * slope (sin t) + u * borromeanRadius t) * cos t = 0 := hk 3
    exact cos_sin_ne_zero t ⟨(mul_eq_zero.1 h3).resolve_left (factorB_pos hu t _).ne',
      (mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left (factorB_pos hu t _).ne'⟩

/-- The curves of the second stage are closed. -/
theorem stageB_periodic (u : ℝ) (i : Fin 3) : Function.Periodic (stageB u i) (2 * π) := by
  intro t
  have e : t + 2 * π + π / 2 = t + π / 2 + 2 * π := by ring
  match i with
  | 0 => simp only [stageB, sin_add_two_pi, cos_add_two_pi, e, borromeanHeight_add_two_pi,
      borromeanRadius_add_two_pi]
  | 1 => simp only [stageB, sin_add_two_pi, cos_add_two_pi, borromeanHeight_add_two_pi,
      borromeanRadius_add_two_pi]
  | 2 => simp only [stageB, sin_add_two_pi, cos_add_two_pi, borromeanHeight_add_two_pi,
      borromeanRadius_add_two_pi]

/-- A curve `m (sin, cos)` in the plane with `m ≠ 0` has nowhere a velocity that is a multiple
of the position. -/
theorem radial_vel {m : ℝ → ℝ} (hm : Differentiable ℝ m) {t μ : ℝ} (h0 : m t ≠ 0)
    (h1 : deriv (fun τ => m τ * sin τ) t = μ * (m t * sin t))
    (h2 : deriv (fun τ => m τ * cos τ) t = μ * (m t * cos t)) : False := by
  have d1 : HasDerivAt (fun τ => m τ * sin τ) (deriv m t * sin t + m t * cos t) t :=
    (hm t).hasDerivAt.mul (hasDerivAt_sin t)
  have d2 : HasDerivAt (fun τ => m τ * cos τ) (deriv m t * cos t + m t * -sin t) t :=
    (hm t).hasDerivAt.mul (hasDerivAt_cos t)
  rw [d1.deriv] at h1
  rw [d2.deriv] at h2
  have e := sin_sq_add_cos_sq t
  have h : m t * (sin t ^ 2 + cos t ^ 2) = 0 := by
    linear_combination cos t * h1 - sin t * h2
  rw [e, mul_one] at h
  exact h0 h

/-- A convex combination of two smooth functions is differentiable. -/
theorem differentiable_convex {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (u : ℝ) : Differentiable ℝ fun τ => (1 - u) * f τ + u * g τ :=
  ((hf.differentiable (by simp)).const_mul _).add ((hg.differentiable (by simp)).const_mul _)

/-- The quotient at a sine is a smooth function. -/
theorem contDiff_slope_sin : ContDiff ℝ ∞ fun τ : ℝ => slope (sin τ) :=
  contDiff_slope.comp contDiff_sin

/-- No curve of the second stage has a velocity that is a multiple of the position. -/
theorem stageB_vel {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (t μ : ℝ) :
    ∃ k, deriv (fun τ => stageB u i τ k) t ≠ μ * stageB u i t k := by
  by_contra hcon
  rw [not_exists] at hcon
  have hk : ∀ k, deriv (fun τ => stageB u i τ k) t = μ * stageB u i t k := fun k =>
    not_not.1 (hcon k)
  match i with
  | 0 =>
    exact radial_vel (differentiable_convex contDiff_slope_sin
      (contDiff_borromeanRadius.comp (contDiff_id.add contDiff_const)) u)
      (factorB_pos hu t (t + π / 2)).ne' (hk 1) (hk 2)
  | 1 =>
    exact radial_vel (differentiable_convex contDiff_const contDiff_borromeanRadius u)
      (factorB_one_pos hu t).ne' (hk 3) (hk 2)
  | 2 =>
    have hm := differentiable_convex contDiff_slope_sin contDiff_borromeanRadius u
    have d1 : HasDerivAt
        (fun τ => ((1 - u) * slope (sin τ) + u * borromeanRadius τ) * sin τ)
        (deriv (fun τ => (1 - u) * slope (sin τ) + u * borromeanRadius τ) t * sin t +
          ((1 - u) * slope (sin t) + u * borromeanRadius t) * cos t) t :=
      (hm t).hasDerivAt.mul (hasDerivAt_sin t)
    have h1 : -(deriv (fun τ => (1 - u) * slope (sin τ) + u * borromeanRadius τ) t * sin t +
          ((1 - u) * slope (sin t) + u * borromeanRadius t) * cos t) =
        μ * -(((1 - u) * slope (sin t) + u * borromeanRadius t) * sin t) :=
      d1.neg.deriv.symm.trans (hk 1)
    exact radial_vel hm (factorB_pos hu t t).ne' (by rw [d1.deriv]; linarith) (hk 3)

/-- A curve of the second stage meets each ray from the origin at most once. -/
theorem stageB_self {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (s t c : ℝ) (hc : 0 < c)
    (h : stageB u i s = c • stageB u i t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hk : ∀ k, stageB u i s k = c * stageB u i t k := fun k => by rw [h]; rfl
  match i with
  | 0 =>
    have h1 : ((1 - u) * slope (sin s) + u * borromeanRadius (s + π / 2)) * sin s =
        c * (((1 - u) * slope (sin t) + u * borromeanRadius (t + π / 2)) * sin t) := hk 1
    have h2 : ((1 - u) * slope (sin s) + u * borromeanRadius (s + π / 2)) * cos s =
        c * (((1 - u) * slope (sin t) + u * borromeanRadius (t + π / 2)) * cos t) := hk 2
    exact exists_int_of_mul_sin_cos (factorB_pos hu s _) (mul_pos hc (factorB_pos hu t _))
      (by rw [h1]; ring) (by rw [h2]; ring)
  | 1 =>
    have h2 : ((1 - u) * 1 + u * borromeanRadius s) * cos s =
        c * (((1 - u) * 1 + u * borromeanRadius t) * cos t) := hk 2
    have h3 : ((1 - u) * 1 + u * borromeanRadius s) * sin s =
        c * (((1 - u) * 1 + u * borromeanRadius t) * sin t) := hk 3
    exact exists_int_of_mul_sin_cos (factorB_one_pos hu s) (mul_pos hc (factorB_one_pos hu t))
      (by rw [h3]; ring) (by rw [h2]; ring)
  | 2 =>
    have h1 : -(((1 - u) * slope (sin s) + u * borromeanRadius s) * sin s) =
        c * -(((1 - u) * slope (sin t) + u * borromeanRadius t) * sin t) := hk 1
    have h3 : ((1 - u) * slope (sin s) + u * borromeanRadius s) * cos s =
        c * (((1 - u) * slope (sin t) + u * borromeanRadius t) * cos t) := hk 3
    exact exists_int_of_mul_sin_cos (factorB_pos hu s s) (mul_pos hc (factorB_pos hu t t))
      (by linear_combination (-1 : ℝ) * h1) (by rw [h3]; ring)

/-- The height `-cos (2θ) / 3` a quarter turn after a zero of the sine. -/
theorem borromeanHeight_add_of_sin_eq_zero {s : ℝ} (h : sin s = 0) :
    borromeanHeight (s + π / 2) = 1 / 3 :=
  borromeanHeight_of_cos_eq_zero (by rw [cos_add_pi_div_two, h, neg_zero])

/-- The height `-cos (2θ) / 3` a quarter turn after a zero of the cosine. -/
theorem borromeanHeight_add_of_cos_eq_zero {s : ℝ} (h : cos s = 0) :
    borromeanHeight (s + π / 2) = -1 / 3 :=
  borromeanHeight_of_sin_eq_zero (by rw [sin_add_pi_div_two, h])

/-- Two different curves of the second stage do not meet the same ray from the origin: they
could only do so on one of the three great circles through the poles of the first coordinate,
and there one of them is above the other. -/
theorem stageB_disj {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 3) (hij : i < j)
    (s t c : ℝ) (hc : 0 < c) : stageB u i s ≠ c • stageB u j t := by
  intro h
  have hk : ∀ k, stageB u i s k = c * stageB u j t k := fun k => by rw [h]; rfl
  obtain ⟨hu0, hu1⟩ := hu
  have hcu : 0 ≤ c * u := mul_nonneg hc.le hu0
  have hcu' : 0 ≤ c * (1 - u) := mul_nonneg hc.le (by linarith)
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  · have h0 : (1 - u) * cos (2 * π / 3 * sin s) + u * borromeanHeight (s + π / 2) =
        c * (u * borromeanHeight t) := hk 0
    have h1 : ((1 - u) * slope (sin s) + u * borromeanRadius (s + π / 2)) * sin s = c * 0 :=
      hk 1
    have h3 : (0 : ℝ) = c * (((1 - u) * 1 + u * borromeanRadius t) * sin t) := hk 3
    rw [mul_zero] at h1
    have hs : sin s = 0 := (mul_eq_zero.1 h1).resolve_left (factorB_pos ⟨hu0, hu1⟩ s _).ne'
    have ht : sin t = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hc.ne')).resolve_left
        (factorB_one_pos ⟨hu0, hu1⟩ t).ne'
    rw [hs, mul_zero, cos_zero, borromeanHeight_add_of_sin_eq_zero hs,
      borromeanHeight_of_sin_eq_zero ht] at h0
    nlinarith
  · have h0 : (1 - u) * cos (2 * π / 3 * sin s) + u * borromeanHeight (s + π / 2) =
        c * ((1 - u) * -cos (2 * π / 3 * sin t) + u * borromeanHeight t) := hk 0
    have h2 : ((1 - u) * slope (sin s) + u * borromeanRadius (s + π / 2)) * cos s = c * 0 :=
      hk 2
    have h3 : (0 : ℝ) = c * (((1 - u) * slope (sin t) + u * borromeanRadius t) * cos t) := hk 3
    rw [mul_zero] at h2
    have hs : cos s = 0 := (mul_eq_zero.1 h2).resolve_left (factorB_pos ⟨hu0, hu1⟩ s _).ne'
    have ht : cos t = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hc.ne')).resolve_left
        (factorB_pos ⟨hu0, hu1⟩ t _).ne'
    rw [cos_two_pi_div_three_mul_sin hs, cos_two_pi_div_three_mul_sin ht,
      borromeanHeight_add_of_cos_eq_zero hs, borromeanHeight_of_cos_eq_zero ht] at h0
    nlinarith
  · have h0 : u * borromeanHeight s =
        c * ((1 - u) * -cos (2 * π / 3 * sin t) + u * borromeanHeight t) := hk 0
    have h1 : (0 : ℝ) = c * -(((1 - u) * slope (sin t) + u * borromeanRadius t) * sin t) := hk 1
    have h2 : ((1 - u) * 1 + u * borromeanRadius s) * cos s = c * 0 := hk 2
    rw [mul_zero] at h2
    have hs : cos s = 0 := (mul_eq_zero.1 h2).resolve_left (factorB_one_pos ⟨hu0, hu1⟩ s).ne'
    have ht : sin t = 0 := (mul_eq_zero.1 (neg_eq_zero.1
      ((mul_eq_zero.1 h1.symm).resolve_left hc.ne'))).resolve_left
        (factorB_pos ⟨hu0, hu1⟩ t _).ne'
    rw [ht, mul_zero, cos_zero, borromeanHeight_of_cos_eq_zero hs,
      borromeanHeight_of_sin_eq_zero ht] at h0
    nlinarith

/-- Two vectors of `ℝ⁴` with equal coordinates are equal. -/
theorem vec_congr {a b c d a' b' c' d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : (!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4)) = !₂[a', b', c', d'] := by
  rw [ha, hb, hc, hd]

/-- The curves at the end of the first stage are the curves at the beginning of the second
stage. -/
theorem stageA_one (i : Fin 3) (t : ℝ) : stageA 1 i t = stageB 0 i t := by
  match i with
  | 0 =>
    exact vec_congr (by ring) (by rw [← sin_mul_slope]; ring) (by rw [factorA]; ring) rfl
  | 1 => exact vec_congr (by ring) rfl (by ring) (by ring)
  | 2 =>
    exact vec_congr (by ring) (by rw [← sin_mul_slope]; ring) rfl (by rw [factorA]; ring)

/-- **The second stage.**  A link of the 3-sphere that is the radial projection of the curves at
the end of the first stage is isotopic to the link that is the radial projection of the curves
`stageB 1`. -/
theorem exists_isotopic_stageB (E : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hE : ∀ i t, (E i t : EuclideanSpace ℝ (Fin 4)) = ‖stageA 1 i t‖⁻¹ • stageA 1 i t) :
    ∃ F : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (∀ i t, (F i t : EuclideanSpace ℝ (Fin 4)) = ‖stageB 1 i t‖⁻¹ • stageB 1 i t) ∧
        E.IsotopicB F := by
  refine Link.exists_isotopic_of_rayFamily E stageB contDiff_stageB
    (fun u hu => stageB_ne_zero hu) (fun u _ => stageB_periodic u) (fun u hu => stageB_vel hu)
    (fun u hu => stageB_self hu) (fun u hu => stageB_disj hu) fun i t => ?_
  refine ⟨‖stageA 1 i t‖⁻¹, inv_pos.2 (norm_pos_iff.2 (stageA_ne_zero 1 i t)), ?_⟩
  rw [hE, stageA_one]

/-! ### The rotation of the coordinates -/

/-- The composition of three quarter turns in coordinate planes of `ℝ⁴` is the map
`(x₀, x₁, x₂, x₃) ↦ (-x₁, x₂, x₃, x₀)`. -/
theorem rotation_apply (x : EuclideanSpace ℝ (Fin 4)) :
    InnerProductGeometry.coordRotation (2 : Fin 4) 3 (by decide) (-(π / 2))
      (InnerProductGeometry.coordRotation (1 : Fin 4) 2 (by decide) (-(π / 2))
        (InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) (π / 2) x)) =
      !₂[-x 1, x 2, x 3, x 0] := by
  ext k
  fin_cases k <;>
    simp [InnerProductGeometry.coordRotation_apply, cos_pi_div_two, sin_pi_div_two]

/-- The rotation of the coordinates carries the curves at the end of the second stage to the
three curves of the Borromean rings, renumbered, the first one with its parameter shifted by a
quarter turn. -/
theorem rotation_stageB (i : Fin 3) (t : ℝ) :
    (!₂[-stageB 1 i t 1, stageB 1 i t 2, stageB 1 i t 3, stageB 1 i t 0] :
      EuclideanSpace ℝ (Fin 4)) =
      borromeanCurve ((finRotate 3).symm i) (t + ![π / 2, 0, 0] i) := by
  match i with
  | 0 =>
    show (!₂[-(((1 - 1) * slope (sin t) + 1 * borromeanRadius (t + π / 2)) * sin t),
      ((1 - 1) * slope (sin t) + 1 * borromeanRadius (t + π / 2)) * cos t, 0,
      (1 - 1) * cos (2 * π / 3 * sin t) + 1 * borromeanHeight (t + π / 2)] :
      EuclideanSpace ℝ (Fin 4)) =
      !₂[borromeanRadius (t + π / 2) * cos (t + π / 2),
        borromeanRadius (t + π / 2) * sin (t + π / 2), 0, borromeanHeight (t + π / 2)]
    rw [cos_add_pi_div_two, sin_add_pi_div_two]
    exact vec_congr (by ring) (by ring) rfl (by ring)
  | 1 =>
    show (!₂[-0, ((1 - 1) * 1 + 1 * borromeanRadius t) * cos t,
      ((1 - 1) * 1 + 1 * borromeanRadius t) * sin t, 1 * borromeanHeight t] :
      EuclideanSpace ℝ (Fin 4)) =
      !₂[0, borromeanRadius (t + 0) * cos (t + 0), borromeanRadius (t + 0) * sin (t + 0),
        borromeanHeight (t + 0)]
    rw [add_zero]
    exact vec_congr (by ring) (by ring) (by ring) (by ring)
  | 2 =>
    show (!₂[- -(((1 - 1) * slope (sin t) + 1 * borromeanRadius t) * sin t), 0,
      ((1 - 1) * slope (sin t) + 1 * borromeanRadius t) * cos t,
      (1 - 1) * -cos (2 * π / 3 * sin t) + 1 * borromeanHeight t] :
      EuclideanSpace ℝ (Fin 4)) =
      !₂[borromeanRadius (t + 0) * sin (t + 0), 0, borromeanRadius (t + 0) * cos (t + 0),
        borromeanHeight (t + 0)]
    rw [add_zero]
    exact vec_congr (by ring) rfl (by ring) (by ring)

/-- **The Bing double of the Hopf link is the Borromean rings.**  A link of the 3-sphere whose
components are the images of the two curves of the Bing pattern under the first solid torus of
the untwisted tube `Kirby.hopfTube 0` of the complex Hopf link, with the second great circle of
the complex Hopf link between them, is isotopic to the Borromean rings with the components
renumbered. -/
theorem isotopic_reindex_borromeanRings
    (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ s, D 0 s = Kirby.hopfTube 0 0 (bingPattern 0 s))
    (h₁ : ∀ s, D 1 s = Kirby.complexHopf 1 s)
    (h₂ : ∀ s, D 2 s = Kirby.hopfTube 0 0 (bingPattern 1 s)) :
    (borromeanRings.reindex (finRotate 3).symm).IsotopicB D := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨E, hE, hDE⟩ := exists_isotopic_stageA D h₀ h₁ h₂
  obtain ⟨F, hF, hEF⟩ := exists_isotopic_stageB E hE
  have h1 := Link.isotopic_rotate_coordRotation F (i := (0 : Fin 4)) (j := 1) (by decide) (π / 2)
  have h2 := Link.isotopic_rotate_coordRotation
    (F.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) (π / 2)))
    (i := (1 : Fin 4)) (j := 2) (by decide) (-(π / 2))
  have h3 := Link.isotopic_rotate_coordRotation
    ((F.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) (π / 2))).rotate
      (InnerProductGeometry.coordRotation (1 : Fin 4) 2 (by decide) (-(π / 2))))
    (i := (2 : Fin 4)) (j := 3) (by decide) (-(π / 2))
  refine ((Link.isotopic_shift ![π / 2, 0, 0] fun i t => ?_).trans
    (hDE.trans (hEF.trans (h1.trans (h2.trans h3)))).symm)
  apply Subtype.ext
  have hb : ‖borromeanCurve ((finRotate 3).symm i) (t + ![π / 2, 0, 0] i)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (borromeanCurve_mem_sphere _ _)
  have hw : ∀ x : EuclideanSpace ℝ (Fin 4),
      ‖(!₂[-x 1, x 2, x 3, x 0] : EuclideanSpace ℝ (Fin 4))‖ = ‖x‖ := by
    intro x
    rw [← rotation_apply, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  have hn : ‖stageB 1 i t‖ = 1 := by rw [← hw, rotation_stageB, hb]
  simp only [Link.coe_rotate_apply, Link.reindex_apply]
  rw [hF, hn, inv_one, one_smul, rotation_apply, rotation_stageB]
  rfl

/-! ### The Hopf link -/

/-- The two curves of the isotopy from the Hopf link of `ℝ³`, seen in the 3-sphere, to the
complex Hopf link, in `ℝ⁴`, before normalisation.  The curve `0` is the great circle
`(cos t, sin t, 0, 0)`; the curve `1` goes from the image `(2 (1 + cos t), 0, 2 sin t,
1 + 2 cos t)` of the circle `(1 + cos t, 0, sin t)` to the great circle
`(0, 0, 2 sin t, 2 cos t)`. -/
def stageH (u : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 4)
  | 0 => fun t => !₂[cos t, sin t, 0, 0]
  | 1 => fun t => !₂[(1 - u) * (2 * (1 + cos t)), 0, 2 * sin t, (1 - u) + 2 * cos t]

/-- The curves of the isotopy of the Hopf link are jointly smooth. -/
theorem contDiff_stageH (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => stageH p.1 i p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
  fin_cases i
  · exact contDiff_vec hc hs contDiff_const contDiff_const
  · exact contDiff_vec (hu.mul (contDiff_const.mul (contDiff_const.add hc))) contDiff_const
      (contDiff_const.mul hs) (hu.add (contDiff_const.mul hc))

/-- The second curve does not pass through the points `(±1, 0, 0, 0)`-direction of the first
one: where its sine vanishes, its last coordinate does not. -/
theorem stageH_aux {u t : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : sin t = 0)
    (h : (1 - u) + 2 * cos t = 0) : False := by
  have e := sin_sq_add_cos_sq t
  rw [hs] at e
  obtain ⟨h0, h1⟩ := hu
  nlinarith

/-- The curves of the isotopy of the Hopf link avoid the origin. -/
theorem stageH_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    stageH u i t ≠ 0 := by
  intro h
  have hk : ∀ k, stageH u i t k = 0 := fun k => by rw [h]; rfl
  match i with
  | 0 => exact cos_sin_ne_zero t ⟨hk 0, hk 1⟩
  | 1 =>
    have h2 : 2 * sin t = 0 := hk 2
    exact stageH_aux hu (by linarith) (hk 3)

/-- The curves of the isotopy of the Hopf link are closed. -/
theorem stageH_periodic (u : ℝ) (i : Fin 2) : Function.Periodic (stageH u i) (2 * π) := by
  intro t
  match i with
  | 0 => simp only [stageH, sin_add_two_pi, cos_add_two_pi]
  | 1 => simp only [stageH, sin_add_two_pi, cos_add_two_pi]

/-- No curve of the isotopy of the Hopf link has a velocity that is a multiple of the
position. -/
theorem stageH_vel {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (t μ : ℝ) :
    ∃ k, deriv (fun τ => stageH u i τ k) t ≠ μ * stageH u i t k := by
  by_contra hcon
  rw [not_exists] at hcon
  have hk : ∀ k, deriv (fun τ => stageH u i τ k) t = μ * stageH u i t k := fun k =>
    not_not.1 (hcon k)
  match i with
  | 0 =>
    have h0 : -sin t = μ * cos t := (hasDerivAt_cos t).deriv.symm.trans (hk 0)
    have h1 : cos t = μ * sin t := (hasDerivAt_sin t).deriv.symm.trans (hk 1)
    have hs : sin t = 0 := by
      have h : sin t * (1 + μ ^ 2) = 0 := by linear_combination (-1 : ℝ) * h0 + (-μ) * h1
      exact (mul_eq_zero.1 h).resolve_right (by positivity)
    rw [hs, mul_zero] at h1
    exact cos_sin_ne_zero t ⟨h1, hs⟩
  | 1 =>
    have d0 : HasDerivAt (fun τ => (1 - u) * (2 * (1 + cos τ))) ((1 - u) * (2 * -sin t)) t :=
      (((hasDerivAt_cos t).const_add 1).const_mul 2).const_mul (1 - u)
    have d2 : HasDerivAt (fun τ => 2 * sin τ) (2 * cos t) t := (hasDerivAt_sin t).const_mul 2
    have d3 : HasDerivAt (fun τ => (1 - u) + 2 * cos τ) (2 * -sin t) t :=
      ((hasDerivAt_cos t).const_mul 2).const_add (1 - u)
    have hC : (1 - u) * (2 * -sin t) = μ * ((1 - u) * (2 * (1 + cos t))) :=
      d0.deriv.symm.trans (hk 0)
    have hA : 2 * cos t = μ * (2 * sin t) := d2.deriv.symm.trans (hk 2)
    have hB : 2 * -sin t = μ * ((1 - u) + 2 * cos t) := d3.deriv.symm.trans (hk 3)
    obtain ⟨hu0, hu1⟩ := hu
    have hP : μ * (1 - u) * (1 + u) = 0 := by linear_combination (1 - u) * hB - hC
    have hμ : μ * (1 - u) = 0 := (mul_eq_zero.1 hP).resolve_right (by linarith)
    have hs : sin t = 0 := by
      have h : sin t * (1 + μ ^ 2) = 0 := by
        linear_combination (-1 / 2 : ℝ) * hB + (-μ / 2) * hA + (-1 / 2 : ℝ) * hμ
      exact (mul_eq_zero.1 h).resolve_right (by positivity)
    rw [hs, mul_zero, mul_zero] at hA
    exact cos_sin_ne_zero t ⟨by linarith, hs⟩

/-- A curve of the isotopy of the Hopf link meets each ray from the origin at most once. -/
theorem stageH_self {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (s t c : ℝ) (hc : 0 < c)
    (h : stageH u i s = c • stageH u i t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hk : ∀ k, stageH u i s k = c * stageH u i t k := fun k => by rw [h]; rfl
  match i with
  | 0 =>
    have h0 : cos s = c * cos t := hk 0
    have h1 : sin s = c * sin t := hk 1
    exact exists_int_of_mul_sin_cos one_pos hc (by rw [one_mul]; exact h1)
      (by rw [one_mul]; exact h0)
  | 1 =>
    have hX : (1 - u) * (2 * (1 + cos s)) = c * ((1 - u) * (2 * (1 + cos t))) := hk 0
    have hY : 2 * sin s = c * (2 * sin t) := hk 2
    have hZ : (1 - u) + 2 * cos s = c * ((1 - u) + 2 * cos t) := hk 3
    obtain ⟨hu0, hu1⟩ := hu
    have hQ : (1 - u) * (1 - c) * (1 + u) = 0 := by linear_combination hX - (1 - u) * hZ
    have hR : (1 - u) * (1 - c) = 0 := (mul_eq_zero.1 hQ).resolve_right (by linarith)
    exact exists_int_of_mul_sin_cos one_pos hc (by linear_combination (1 / 2 : ℝ) * hY)
      (by linear_combination (1 / 2 : ℝ) * hZ - (1 / 2 : ℝ) * hR)

/-- The two curves of the isotopy of the Hopf link do not meet the same ray from the origin. -/
theorem stageH_disj {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) (hij : i < j)
    (s t c : ℝ) (hc : 0 < c) : stageH u i s ≠ c • stageH u j t := by
  intro h
  have hk : ∀ k, stageH u i s k = c * stageH u j t k := fun k => by rw [h]; rfl
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  have h2 : (0 : ℝ) = c * (2 * sin t) := hk 2
  have h3 : (0 : ℝ) = c * ((1 - u) + 2 * cos t) := hk 3
  have hs : sin t = 0 := by
    have := (mul_eq_zero.1 h2.symm).resolve_left hc.ne'
    linarith
  exact stageH_aux hu hs ((mul_eq_zero.1 h3.symm).resolve_left hc.ne')

/-- The normalisation of a positive multiple of a unit vector is that unit vector. -/
theorem normalize_smul {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) {a : ℝ} (ha : 0 < a) :
    ‖a • y‖⁻¹ • a • y = y := by
  rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos ha, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul]

/-- **The Hopf link in the 3-sphere.**  The Hopf link of `ℝ³`, seen in the 3-sphere, is isotopic
to the complex Hopf link with its second component reversed. -/
theorem isotopic_toSphere_hopfLink :
    hopfLink.toSphere.IsotopicB (Kirby.complexHopf.reorient ![false, true]) := by
  obtain ⟨E, hE, hiso⟩ := Link.exists_isotopic_of_rayFamily hopfLink.toSphere stageH
    contDiff_stageH (fun u hu => stageH_ne_zero hu) (fun u _ => stageH_periodic u)
    (fun u hu => stageH_vel hu) (fun u hu => stageH_self hu) (fun u hu => stageH_disj hu)
    fun i t => by
      rw [Link.toSphere_apply, stereoInv_coe, hopfLink_apply]
      match i with
      | 0 =>
        have hx : ‖(!₂[cos t, sin t, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          simp
        refine ⟨(‖hopfCurve 0 t‖ ^ 2 + 1)⁻¹ * 2, by positivity, ?_⟩
        rw [mul_smul]
        congr 1
        ext k
        fin_cases k <;> simp [stereoVec, hopfCurve, stageH, hx]
      | 1 =>
        have hx : ‖(!₂[1 + cos t, 0, sin t] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2 + 2 * cos t := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          simp
          nlinarith [sin_sq_add_cos_sq t]
        refine ⟨(‖hopfCurve 1 t‖ ^ 2 + 1)⁻¹, by positivity, ?_⟩
        congr 1
        ext k
        fin_cases k <;> simp [stereoVec, hopfCurve, stageH, hx]
        ring
  refine hiso.trans (Link.isotopic_shift ![0, -(π / 2)] fun i t => ?_).symm
  apply Subtype.ext
  rw [hE]
  match i with
  | 0 =>
    have e : stageH 1 0 t = (1 : ℝ) • ((Kirby.complexHopf.reorient ![false, true] 0
        (t + ![0, -(π / 2)] 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := by
      rw [one_smul]
      show stageH 1 0 t = ((Kirby.complexHopf 0 (t + 0) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      rw [Kirby.coe_complexHopf_zero, add_zero]
      rfl
    rw [e]
    exact normalize_smul (mem_sphere_zero_iff_norm.1 (Subtype.coe_prop _)) one_pos
  | 1 =>
    have e : stageH 1 1 t = (2 : ℝ) • ((Kirby.complexHopf.reorient ![false, true] 1
        (t + ![0, -(π / 2)] 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := by
      show stageH 1 1 t = (2 : ℝ) • ((Kirby.complexHopf 1 (-(t + -(π / 2))) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      have e' : -(t + -(π / 2)) = π / 2 - t := by ring
      rw [Kirby.coe_complexHopf_one, e', cos_pi_div_two_sub, sin_pi_div_two_sub]
      ext k
      fin_cases k <;> simp [stageH]
    rw [e]
    exact normalize_smul (mem_sphere_zero_iff_norm.1 (Subtype.coe_prop _)) two_pos

end BingBorromean

end Knot

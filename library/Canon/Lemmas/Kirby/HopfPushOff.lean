/-
A band sum of push-offs of the two circles of the complex Hopf link.
-/
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Knot.LinkOfKnots

/-!
# The slid circle of the complex Hopf link and its push-off

In `Kirby.hopfSlide k` the second circle of the complex Hopf link has been slid over the first
one, which carries the framing `k`: it is a band sum of the second circle and the parallel of the
first one with respect to the tube `Kirby.hopfTube k`.  This file pushes the band sum off itself:
it constructs a second band sum, of the push-off `t ↦ (i s, e^{it}) / √(1 + s²)` of the second
circle and the push-off `t ↦ (e^{it}, -e^{ikt}) / √2` of the first one, both curves of the tube,
along a band that misses the first band sum.  The two band sums have linking number `k + 2`.

In the coordinates `(θ, v) ↦ (v, e^{iθ}) / √(1 + |v|²)` of the tube `Kirby.coTubeFun` of the
second circle, the first band is `(x, y) ↦ (πy(1 - (k + 1)x), x e^{-iπy})`; its disc coordinate
has imaginary part `≤ 0`.  The second band is
`(x, y) ↦ ((1 - x)πy + x(kπ(1 - y) + π), (s + (1 - s)x) e^{i(π/2 + x(π/2 - πy))})`, whose disc
coordinate has imaginary part `> 0` off the side `x = 1`.

## Main definitions and results

* `Kirby.pushBand k`: the second band, a map of the plane into the 3-sphere.
* `Kirby.isBand_pushBand`: it is a band between the two push-offs.
* `Kirby.pushSlideKnot k`: the band sum of the two push-offs along it.
* `Kirby.hopfSlidePair k`: the link formed by the slid circle and `pushSlideKnot k`.
* `Kirby.sphereLinkingNumber_hopfSlidePair`: its linking number is `k + 2`.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Real

noncomputable section

namespace Kirby

/-- The modulus `1 / (2√2)` of the disc coordinate of the push-off of the second circle of the
complex Hopf link: the image of the point `i` under the reparametrization of the disc of radius
`1/2` by the plane. -/
def pushRadius : ℝ := 1 / 2 * (√2)⁻¹

/-- The modulus of the push-off is positive. -/
theorem pushRadius_pos : 0 < pushRadius := by
  unfold pushRadius
  positivity

/-- The modulus of the push-off is less than `1/2`. -/
theorem pushRadius_lt_half : pushRadius < 1 / 2 := by
  unfold pushRadius
  have h : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_sqrt_two
  linarith

/-- The point `i` of the plane corresponds to the point `i / (2√2)` of the disc of radius
`1/2`. -/
theorem univBall_half_I :
    OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) Complex.I = (pushRadius : ℂ) * Complex.I := by
  rw [univBall_zero_apply (by norm_num), Complex.norm_I]
  have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h2]
  rfl

/-- The radius `s + (1 - s) x` of the disc coordinate of the second band at the height `x`. -/
def pushBandRadius (x : ℝ) : ℝ := pushRadius + (1 - pushRadius) * x

/-- The angle `π/2 + x (π/2 - πy)` of the disc coordinate of the second band. -/
def pushBandAngle (p : ℝ × ℝ) : ℝ := π / 2 + p.1 * (π / 2 - π * p.2)

/-- The second band of the complex Hopf link in the coordinates of the tube of the second circle:
the map `(x, y) ↦ ((1 - x)πy + x(kπ(1 - y) + π), (s + (1 - s)x) e^{i(π/2 + x(π/2 - πy))})`. -/
def pushBandParam (k : ℤ) (p : ℝ × ℝ) : ℝ × ℂ :=
  ((1 - p.1) * (π * p.2) + p.1 * (k * π * (1 - p.2) + π),
    (pushBandRadius p.1 : ℂ) * Complex.exp ((pushBandAngle p : ℝ) * Complex.I))

/-- The radius of the second band is positive on the half-plane `0 ≤ x`. -/
theorem pushBandRadius_pos {x : ℝ} (hx : 0 ≤ x) : 0 < pushBandRadius x := by
  unfold pushBandRadius
  have h1 := pushRadius_pos
  have h2 := pushRadius_lt_half
  have : 0 ≤ (1 - pushRadius) * x := mul_nonneg (by linarith) hx
  linarith

/-- The second band in tube coordinates is a smooth map. -/
theorem contDiff_pushBandParam (k : ℤ) : ContDiff ℝ ∞ (pushBandParam k) := by
  unfold pushBandParam pushBandRadius pushBandAngle
  refine ContDiff.prodMk (by fun_prop) ?_
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushRadius + (1 - pushRadius) * p.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => π / 2 + p.1 * (π / 2 - π * p.2) := by fun_prop
  refine (Complex.ofRealCLM.contDiff.comp h1).mul ?_
  refine (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp ?_
  exact ContDiff.mul (Complex.ofRealCLM.contDiff.comp h2) contDiff_const

/-- The modulus of the disc coordinate of a point of the second band in tube coordinates. -/
theorem norm_pushBandParam_snd (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ‖(pushBandParam k p).2‖ = pushBandRadius p.1 := by
  unfold pushBandParam
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
    abs_of_pos (pushBandRadius_pos hp)]

/-- The derivative of the second band in tube coordinates along the first variable. -/
theorem hasDerivAt_pushBandParam_fst (k : ℤ) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => pushBandParam k (x, y))
      (-(π * y) + (k * π * (1 - y) + π),
        (((1 - pushRadius : ℝ) : ℂ) +
            ((pushBandRadius x * (π / 2 - π * y) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((pushBandAngle (x, y) : ℝ) * Complex.I)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) * (π * y) + x * (k * π * (1 - y) + π))
      (-(π * y) + (k * π * (1 - y) + π)) x := by
    have h := (((hasDerivAt_id' x).const_sub 1).mul_const (π * y)).fun_add
      ((hasDerivAt_id' x).mul_const ((k : ℝ) * π * (1 - y) + π))
    simpa using h
  have hR : HasDerivAt (fun x : ℝ => ((pushBandRadius x : ℝ) : ℂ))
      (((1 - pushRadius : ℝ) : ℂ)) x := by
    have h : HasDerivAt (fun x : ℝ => pushRadius + (1 - pushRadius) * x) (1 - pushRadius) x := by
      have h' := ((hasDerivAt_id' x).const_mul (1 - pushRadius)).const_add pushRadius
      simpa using h'
    exact h.ofReal_comp
  have hα : HasDerivAt (fun x : ℝ => π / 2 + x * (π / 2 - π * y)) (π / 2 - π * y) x := by
    have h := ((hasDerivAt_id' x).mul_const (π / 2 - π * y)).const_add (π / 2)
    simpa using h
  have hE : HasDerivAt (fun x : ℝ => Complex.exp ((pushBandAngle (x, y) : ℝ) * Complex.I))
      ((π / 2 - π * y) • (Complex.exp ((pushBandAngle (x, y) : ℝ) * Complex.I) * Complex.I)) x :=
    HasDerivAt.scomp (g₁ := fun θ : ℝ => Complex.exp (θ * Complex.I)) x
      (Knot.Tube.hasDerivAt_cexp_mul_I (pushBandAngle (x, y))) hα
  have h2 := hR.mul hE
  refine h1.prodMk (h2.congr_deriv ?_)
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The derivative of the second band in tube coordinates along the second variable. -/
theorem hasDerivAt_pushBandParam_snd (k : ℤ) (x y : ℝ) :
    HasDerivAt (fun y : ℝ => pushBandParam k (x, y))
      ((1 - x) * π - x * (k * π),
        ((-(pushBandRadius x * (π * x)) : ℝ) : ℂ) * Complex.I *
          Complex.exp ((pushBandAngle (x, y) : ℝ) * Complex.I)) y := by
  have h1 : HasDerivAt (fun y : ℝ => (1 - x) * (π * y) + x * (k * π * (1 - y) + π))
      ((1 - x) * π - x * (k * π)) y := by
    have h := (((hasDerivAt_id' y).const_mul π).const_mul (1 - x)).fun_add
      (((((hasDerivAt_id' y).const_sub 1).const_mul ((k : ℝ) * π)).add_const π).const_mul x)
    exact h.congr_deriv (by ring)
  have hα : HasDerivAt (fun y : ℝ => π / 2 + x * (π / 2 - π * y)) (-(π * x)) y := by
    have h := ((((hasDerivAt_id' y).const_mul π).const_sub (π / 2)).const_mul x).const_add (π / 2)
    exact h.congr_deriv (by ring)
  have hE : HasDerivAt (fun y : ℝ => Complex.exp ((pushBandAngle (x, y) : ℝ) * Complex.I))
      ((-(π * x)) • (Complex.exp ((pushBandAngle (x, y) : ℝ) * Complex.I) * Complex.I)) y :=
    HasDerivAt.scomp (g₁ := fun θ : ℝ => Complex.exp (θ * Complex.I)) y
      (Knot.Tube.hasDerivAt_cexp_mul_I (pushBandAngle (x, y))) hα
  have h2 := hE.const_mul ((pushBandRadius x : ℝ) : ℂ)
  refine h1.prodMk (h2.congr_deriv ?_)
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The differential of the second band in tube coordinates is injective at every point of the
half-plane `0 ≤ x`. -/
theorem fderiv_pushBandParam_injective (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    Function.Injective (fderiv ℝ (pushBandParam k) p) := by
  set L := fderiv ℝ (pushBandParam k) p with hL
  have hq : HasFDerivAt (pushBandParam k) L p :=
    (((contDiff_pushBandParam k).differentiable (by simp)) p).hasFDerivAt
  have hℓ₁ : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hℓ₂ : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hq₁ : HasFDerivAt (pushBandParam k) L ((fun x : ℝ => (x, p.2)) p.1) := hq
  have hq₂ : HasFDerivAt (pushBandParam k) L ((fun y : ℝ => (p.1, y)) p.2) := hq
  have c₁ : HasDerivAt (fun x : ℝ => pushBandParam k (x, p.2)) (L ((1 : ℝ), (0 : ℝ))) p.1 :=
    HasFDerivAt.comp_hasDerivAt (l := pushBandParam k) p.1 hq₁ hℓ₁
  have c₂ : HasDerivAt (fun y : ℝ => pushBandParam k (p.1, y)) (L ((0 : ℝ), (1 : ℝ))) p.2 :=
    HasFDerivAt.comp_hasDerivAt (l := pushBandParam k) p.2 hq₂ hℓ₂
  have e₁ := c₁.unique (hasDerivAt_pushBandParam_fst k p.1 p.2)
  have e₂ := c₂.unique (hasDerivAt_pushBandParam_snd k p.1 p.2)
  have hR := pushBandRadius_pos hp
  have hs := pushRadius_lt_half
  have hpi := Real.pi_pos
  have key : ∀ v : ℝ × ℝ, L v = 0 → v = 0 := by
    intro v hv
    have hdec : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, e₁, e₂] at hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h1 h2
    have hE0 : Complex.exp ((pushBandAngle (p.1, p.2) : ℝ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    have h3 : Complex.exp ((pushBandAngle (p.1, p.2) : ℝ) * Complex.I) *
        (((v.1 * (1 - pushRadius) : ℝ) : ℂ) +
          ((v.1 * (pushBandRadius p.1 * (π / 2 - π * p.2)) -
            v.2 * (pushBandRadius p.1 * (π * p.1)) : ℝ) : ℂ) * Complex.I) = 0 := by
      rw [← h2]
      simp only [Complex.real_smul]
      push_cast
      ring
    have h4 := (mul_eq_zero.1 h3).resolve_left hE0
    have h5 : v.1 * (1 - pushRadius) = 0 := by simpa using congrArg Complex.re h4
    have h6 : v.1 * (pushBandRadius p.1 * (π / 2 - π * p.2)) -
        v.2 * (pushBandRadius p.1 * (π * p.1)) = 0 := by simpa using congrArg Complex.im h4
    have h7 : v.1 = 0 := (mul_eq_zero.1 h5).resolve_right (by linarith)
    rw [h7] at h6 h1
    have h8 : v.2 * p.1 = 0 := by
      have h9 : pushBandRadius p.1 * π * (v.2 * p.1) = 0 := by linear_combination -h6
      exact (mul_eq_zero.1 h9).resolve_left (mul_pos hR hpi).ne'
    have h10 : π * v.2 = 0 := by linear_combination h1 + (π + k * π) * h8
    exact Prod.ext h7 ((mul_eq_zero.1 h10).resolve_left hpi.ne')
  intro a b hab
  have h0 : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.1 (key _ h0)

/-- The second band of the complex Hopf link, as a map of the plane into `ℝ⁴`. -/
def pushBandFun (k : ℤ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) := coTubeFun (pushBandParam k p)

/-- The second band is a smooth map into `ℝ⁴`. -/
theorem contDiff_pushBandFun (k : ℤ) : ContDiff ℝ ∞ (pushBandFun k) :=
  contDiff_coTubeFun.comp (contDiff_pushBandParam k)

/-- The second band lies on the unit sphere. -/
theorem pushBandFun_mem_sphere (k : ℤ) (p : ℝ × ℝ) :
    pushBandFun k p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  coTubeFun_mem_sphere _

/-- The differential of the second band, as a map into `ℝ⁴`, is injective at every point of the
half-plane `0 ≤ x`. -/
theorem fderiv_pushBandFun_injective (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    Function.Injective (fderiv ℝ (pushBandFun k) p) := by
  have h1 : HasFDerivAt coTubeFun (fderiv ℝ coTubeFun (pushBandParam k p)) (pushBandParam k p) :=
    ((contDiff_coTubeFun.differentiable (by simp)) _).hasFDerivAt
  have h2 : HasFDerivAt (pushBandParam k) (fderiv ℝ (pushBandParam k) p) p :=
    (((contDiff_pushBandParam k).differentiable (by simp)) p).hasFDerivAt
  have h3 : fderiv ℝ (pushBandFun k) p =
      (fderiv ℝ coTubeFun (pushBandParam k p)).comp (fderiv ℝ (pushBandParam k) p) :=
    (h1.comp p h2).fderiv
  rw [h3, ContinuousLinearMap.coe_comp]
  exact (fderiv_coTubeFun_injective _).comp (fderiv_pushBandParam_injective k hp)

/-- The chart of the second band of the complex Hopf link, as a map of the plane into the
3-sphere: `(x, y) ↦ (r e^{iα}, e^{iθ}) / √(1 + r²)` with `r = s + (1 - s)x`,
`α = π/2 + x(π/2 - πy)` and `θ = (1 - x)πy + x(kπ(1 - y) + π)`. -/
def pushBand (k : ℤ) : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict (pushBandFun k) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (pushBandFun_mem_sphere k)

/-- The point of `ℝ⁴` underlying a point of the second band. -/
theorem coe_pushBand (k : ℤ) (p : ℝ × ℝ) :
    ((pushBand k p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (pushBandParam k p) := rfl

/-- The chart of the second band is a smooth map into the 3-sphere. -/
theorem contMDiff_pushBand (k : ℤ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (pushBand k) :=
  contMDiff_codRestrict_sphere (contDiff_pushBandFun k) (pushBandFun_mem_sphere k)

/-- The differential of the chart of the second band is injective at every point of the
half-plane `0 ≤ x`. -/
theorem mfderiv_pushBand_injective (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (pushBand k) p) :=
  mfderiv_codRestrict_sphere_injective (contDiff_pushBandFun k) (pushBandFun_mem_sphere k) p
    (fderiv_pushBandFun_injective k hp)

/-- The point of `ℝ⁴` underlying a point of the push-off of the second circle of the complex Hopf
link to the point `i`. -/
theorem coe_pushOff_one (k : ℤ) (t : ℝ) :
    (((hopfTube k).pushOff 1 Complex.I 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = coTubeFun (t, (pushRadius : ℂ) * Complex.I) := by
  change hopfTubeFun k 1 (t, Complex.I) = _
  rw [hopfTubeFun_one, univBall_half_I]

/-- The point of `ℝ⁴` underlying a point of the push-off of the first circle of the complex Hopf
link to the point `-1`: the push-off is the curve `t ↦ (e^{it}, -e^{ikt}) / √2`. -/
theorem coe_pushOff_zero (k : ℤ) (t : ℝ) :
    (((hopfTube k).pushOff 0 (-1) 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = tubeFun k (t, -1) := by
  change hopfTubeFun k 0 (t, -1) = _
  rw [hopfTubeFun_zero, univBall_sqrt_two_of_norm_eq_one (by simp)]

/-- The side `x = 0` of the second band runs along the push-off of the second circle. -/
theorem pushBand_zero (k : ℤ) (y : ℝ) :
    pushBand k (0, y) = (hopfTube k).pushOff 1 Complex.I 0 (π * y) := by
  apply Subtype.ext
  rw [coe_pushBand, coe_pushOff_one]
  congr 1
  unfold pushBandParam pushBandRadius pushBandAngle
  refine Prod.ext (by simp) ?_
  simp only [zero_mul, add_zero, mul_zero]
  congr 1
  rw [Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- The side `x = 1` of the second band runs backwards along the push-off of the first circle. -/
theorem pushBand_one (k : ℤ) (y : ℝ) :
    pushBand k (1, y) = (hopfTube k).pushOff 0 (-1) 0 (π - π * y) := by
  apply Subtype.ext
  rw [coe_pushBand, coe_pushOff_zero]
  have hR : pushBandRadius 1 = 1 := by
    unfold pushBandRadius
    ring
  have hα : pushBandAngle (1, y) = π - π * y := by
    unfold pushBandAngle
    ring
  have hn : ‖(pushBandParam k (1, y)).2‖ = ‖((π - π * y, -1) : ℝ × ℂ).2‖ := by
    rw [norm_pushBandParam_snd k (by norm_num), hR]
    simp
  have hρ : rho (pushBandParam k (1, y)) = rho ((π - π * y, -1) : ℝ × ℂ) := rho_eq_of_norm_eq hn
  apply ext_zCoord_wCoord
  · rw [zCoord_coTubeFun, zCoord_tubeFun, hρ]
    congr 1
    simp only [pushBandParam, hR, hα]
    simp
  · rw [wCoord_coTubeFun, wCoord_tubeFun, hρ]
    congr 1
    simp only [pushBandParam, twist]
    have e : ((((1 : ℝ) - 1) * (π * y) + 1 * (k * π * (1 - y) + π) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * ((π - π * y : ℝ) : ℂ) * Complex.I + (π : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I]

/-- On the unit square the angle of the second band lies between `0` and `π`. -/
theorem pushBandAngle_mem_Icc {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    pushBandAngle p ∈ Set.Icc 0 π := by
  rw [mem_unitSquare] at hp
  have hpi := Real.pi_pos
  unfold pushBandAngle
  have h1 : 0 ≤ p.1 * (π * p.2) := mul_nonneg hp.1.1 (mul_nonneg hpi.le hp.2.1)
  have h2 : 0 ≤ p.1 * (π * (1 - p.2)) :=
    mul_nonneg hp.1.1 (mul_nonneg hpi.le (by linarith [hp.2.2]))
  have h3 : 0 ≤ (1 - p.1) * π := mul_nonneg (by linarith [hp.1.2]) hpi.le
  constructor <;> nlinarith

/-- On the unit square off the side `x = 1` the angle of the second band lies strictly between
`0` and `π`. -/
theorem pushBandAngle_mem_Ioo {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) (hx : p.1 < 1) :
    pushBandAngle p ∈ Set.Ioo 0 π := by
  rw [mem_unitSquare] at hp
  have hpi := Real.pi_pos
  unfold pushBandAngle
  have h1 : 0 ≤ p.1 * (π * p.2) := mul_nonneg hp.1.1 (mul_nonneg hpi.le hp.2.1)
  have h2 : 0 ≤ p.1 * (π * (1 - p.2)) :=
    mul_nonneg hp.1.1 (mul_nonneg hpi.le (by linarith [hp.2.2]))
  have h3 : 0 < (1 - p.1) * π := mul_pos (by linarith) hpi
  constructor <;> nlinarith

/-- The real part of the disc coordinate of a point of the second band. -/
theorem pushBandParam_snd_re (k : ℤ) (p : ℝ × ℝ) :
    (pushBandParam k p).2.re = pushBandRadius p.1 * Real.cos (pushBandAngle p) := by
  unfold pushBandParam
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the disc coordinate of a point of the second band. -/
theorem pushBandParam_snd_im (k : ℤ) (p : ℝ × ℝ) :
    (pushBandParam k p).2.im = pushBandRadius p.1 * Real.sin (pushBandAngle p) := by
  unfold pushBandParam
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- On the unit square off the side `x = 1` the disc coordinate of the second band has a positive
imaginary part. -/
theorem pushBandParam_snd_im_pos (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1)
    (hx : p.1 < 1) : 0 < (pushBandParam k p).2.im := by
  rw [pushBandParam_snd_im]
  have h := pushBandAngle_mem_Ioo hp hx
  exact mul_pos (pushBandRadius_pos ((mem_unitSquare.1 hp).1.1))
    (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

/-- The radius of the second band determines the height. -/
theorem pushBandRadius_injective : Function.Injective pushBandRadius := by
  intro x x' h
  unfold pushBandRadius at h
  have hs := pushRadius_lt_half
  have h1 : (1 - pushRadius) * (x - x') = 0 := by linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left (by linarith)
  linarith

/-- The chart of the second band is injective on the unit square. -/
theorem pushBand_injOn (k : ℤ) : Set.InjOn (pushBand k) (Set.Icc (0 : ℝ × ℝ) 1) := by
  intro p hp p' hp' h
  have hα := pushBandAngle_mem_Icc hp
  have hα' := pushBandAngle_mem_Icc hp'
  rw [mem_unitSquare] at hp hp'
  have h' : coTubeFun (pushBandParam k p) = coTubeFun (pushBandParam k p') :=
    congrArg Subtype.val h
  obtain ⟨h1, m, hm⟩ := coTubeFun_injective h'
  have hx : p.1 = p'.1 := by
    have h2 := congrArg norm h1
    rw [norm_pushBandParam_snd k hp.1.1, norm_pushBandParam_snd k hp'.1.1] at h2
    exact pushBandRadius_injective h2
  have hpi := Real.pi_pos
  have hR := pushBandRadius_pos hp.1.1
  have hang : pushBandAngle p = pushBandAngle p' := by
    have h2 := congrArg Complex.re h1
    rw [pushBandParam_snd_re, pushBandParam_snd_re, ← hx] at h2
    exact Real.injOn_cos hα hα' (mul_left_cancel₀ hR.ne' h2)
  have hy : p.2 = p'.2 := by
    rcases eq_or_lt_of_le hp.1.1 with h0 | h0
    · have h0' : p'.1 = 0 := by rw [← hx, ← h0]
      simp only [pushBandParam, ← h0, h0'] at hm
      have h3 : π * (p.2 - p'.2) = π * (2 * m) := by linarith
      have h4 : p.2 - p'.2 = 2 * m := mul_left_cancel₀ hpi.ne' h3
      have h5 : (m : ℝ) < 1 := by linarith [hp.2.2, hp'.2.1]
      have h6 : (-1 : ℝ) < m := by linarith [hp.2.1, hp'.2.2]
      have h7 : m = 0 := by
        have h8 : m < 1 := by exact_mod_cast h5
        have h9 : -1 < m := by exact_mod_cast h6
        omega
      rw [h7] at h4
      simp only [Int.cast_zero, mul_zero] at h4
      linarith
    · unfold pushBandAngle at hang
      rw [← hx] at hang
      have h3 : p.1 * (π * (p.2 - p'.2)) = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_left h0.ne'
      have h5 := (mul_eq_zero.1 h4).resolve_left hpi.ne'
      linarith
  exact Prod.ext hx hy

/-- A point of the second band on the half-plane `0 ≤ x` lies on the push-off of the second
circle exactly if it lies on the side `x = 0`. -/
theorem pushBand_mem_range_pushOff_one_iff (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    pushBand k p ∈ Set.range ((hopfTube k).pushOff 1 Complex.I 0) ↔ p.1 = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : coTubeFun (t, (pushRadius : ℂ) * Complex.I) = coTubeFun (pushBandParam k p) :=
      (coe_pushOff_one k t).symm.trans (congrArg Subtype.val ht)
    have h3 := congrArg norm (coTubeFun_injective h1).1
    rw [norm_pushBandParam_snd k hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pushRadius_pos] at h3
    apply pushBandRadius_injective
    rw [← h3]
    unfold pushBandRadius
    ring
  · intro h0
    have hp' : p = (0, p.2) := Prod.ext h0 rfl
    rw [hp', pushBand_zero]
    exact Set.mem_range_self _

/-- If a point of the twisted tube of the first great circle with a disc coordinate of modulus
`1` is a point of the tube of the second great circle, its disc coordinate there has
modulus `1`. -/
theorem norm_eq_one_of_tubeFun_eq_coTubeFun {k : ℤ} {p q : ℝ × ℂ}
    (h : tubeFun k p = coTubeFun q) (hp : ‖p.2‖ = 1) : ‖q.2‖ = 1 := by
  have hz : (rho p)⁻¹ = (rho q)⁻¹ * ‖q.2‖ := by
    rw [← norm_zCoord_tubeFun k p, ← norm_zCoord_coTubeFun, h]
  have hw : (rho p)⁻¹ * ‖p.2‖ = (rho q)⁻¹ := by
    rw [← norm_wCoord_tubeFun k p, ← norm_wCoord_coTubeFun, h]
  have hpos : 0 < (rho q)⁻¹ := inv_pos.2 (rho_pos _)
  rw [hp, mul_one] at hw
  rw [hw] at hz
  have h2 : (rho q)⁻¹ * 1 = (rho q)⁻¹ * ‖q.2‖ := by
    rw [mul_one]
    exact hz
  exact (mul_left_cancel₀ hpos.ne' h2).symm

/-- A point of the second band on the half-plane `0 ≤ x` lies on the push-off of the first
circle exactly if it lies on the side `x = 1`. -/
theorem pushBand_mem_range_pushOff_zero_iff (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    pushBand k p ∈ Set.range ((hopfTube k).pushOff 0 (-1) 0) ↔ p.1 = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : tubeFun k (t, -1) = coTubeFun (pushBandParam k p) :=
      (coe_pushOff_zero k t).symm.trans (congrArg Subtype.val ht)
    have h2 := norm_eq_one_of_tubeFun_eq_coTubeFun h1 (by simp)
    rw [norm_pushBandParam_snd k hp] at h2
    apply pushBandRadius_injective
    rw [h2]
    unfold pushBandRadius
    ring
  · intro h1
    have hp' : p = (1, p.2) := Prod.ext h1 rfl
    rw [hp', pushBand_one]
    exact Set.mem_range_self _

/-- The chart `pushBand k` is a band between the push-off of the second circle of the complex
Hopf link to the point `i` and the push-off of the first circle to the point `-1`, with respect
to the tube `hopfTube k`. -/
theorem isBand_pushBand (k : ℤ) :
    IsBand (pushBand k) ((hopfTube k).pushOff 1 Complex.I) ((hopfTube k).pushOff 0 (-1)) := by
  refine ⟨contMDiff_pushBand k, pushBand_injOn k,
    fun p hp => mfderiv_pushBand_injective k (mem_unitSquare.1 hp).1.1, fun p hp => ?_,
    fun p hp => ?_⟩
  · rw [carrier_knot]
    exact pushBand_mem_range_pushOff_one_iff k (mem_unitSquare.1 hp).1.1
  · rw [carrier_knot]
    exact pushBand_mem_range_pushOff_zero_iff k (mem_unitSquare.1 hp).1.1

/-- The two push-offs are disjoint. -/
theorem disjoint_pushOff (k : ℤ) :
    Disjoint ((hopfTube k).pushOff 1 Complex.I).carrier ((hopfTube k).pushOff 0 (-1)).carrier := by
  rw [carrier_knot, carrier_knot, Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h : hopfTube k 0 (t, -1) = hopfTube k 1 (s, Complex.I) := ht
  exact absurd ((hopfTube k).injective h).1 (by decide)

/-- The band sum of the push-off of the second circle of the complex Hopf link to the point `i`
and the push-off of the first circle to the point `-1`, with respect to the tube `hopfTube k`,
along the band `pushBand k`. -/
def pushSlideKnot (k : ℤ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  bandSumKnot (pushBand k) ((hopfTube k).pushOff 1 Complex.I) ((hopfTube k).pushOff 0 (-1)) π
    (isBand_pushBand k) (disjoint_pushOff k) (pushBand_zero k) (pushBand_one k)

/-- The knot `pushSlideKnot k` is a band sum of the two push-offs along the band `pushBand k`. -/
theorem isBandSum_pushSlideKnot (k : ℤ) :
    IsBandSum (pushBand k) ((hopfTube k).pushOff 1 Complex.I) ((hopfTube k).pushOff 0 (-1))
      (pushSlideKnot k) :=
  isBandSum_bandSumKnot (isBand_pushBand k) (disjoint_pushOff k) (pushBand_zero k)
    (pushBand_one k)

/-- On the unit square the disc coordinate of the first band, `x e^{-iπy}`, has imaginary part
`≤ 0`. -/
theorem hopfBandParam_snd_im_nonpos (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    (hopfBandParam k p).2.im ≤ 0 := by
  rw [mem_unitSquare] at hp
  have hpi := Real.pi_pos
  unfold hopfBandParam
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have h1 : 0 ≤ Real.sin (π * p.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hp.2.1) (by nlinarith [hp.2.2])
  nlinarith [mul_nonneg hp.1.1 h1]

/-- The push-off of the second circle misses the first band. -/
theorem pushOff_one_ne_hopfBand (k : ℤ) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    (hopfTube k).pushOff 1 Complex.I 0 t ≠ hopfBand k q := by
  intro h
  have h1 : coTubeFun (t, (pushRadius : ℂ) * Complex.I) = coTubeFun (hopfBandParam k q) :=
    (coe_pushOff_one k t).symm.trans (congrArg Subtype.val h)
  have h2 := congrArg Complex.im (coTubeFun_injective h1).1
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
  linarith [pushRadius_pos, hopfBandParam_snd_im_nonpos k hq]

/-- The push-off of the first circle misses the first band. -/
theorem pushOff_zero_ne_hopfBand (k : ℤ) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    (hopfTube k).pushOff 0 (-1) 0 t ≠ hopfBand k q := by
  intro h
  have h1 : tubeFun k (t, -1) = coTubeFun (hopfBandParam k q) :=
    (coe_pushOff_zero k t).symm.trans (congrArg Subtype.val h)
  have h2 := norm_eq_one_of_tubeFun_eq_coTubeFun h1 (by simp)
  rw [norm_hopfBandParam_snd, abs_of_nonneg (mem_unitSquare.1 hq).1.1] at h2
  have hq' : q = (1, q.2) := Prod.ext h2 rfl
  rw [hq', hopfBand_one] at h
  have h3 : hopfTube k 0 (t, -1) = hopfTube k 0 (0 - π * q.2, 1) := h
  have h4 := ((hopfTube k).injective h3).2.1
  norm_num at h4

/-- The second band misses the first band. -/
theorem pushBand_ne_hopfBand (k : ℤ) {p q : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ × ℝ) 1) : pushBand k p ≠ hopfBand k q := by
  intro h
  rcases lt_or_eq_of_le (mem_unitSquare.1 hp).1.2 with hx | hx
  · have h1 : coTubeFun (pushBandParam k p) = coTubeFun (hopfBandParam k q) :=
      congrArg Subtype.val h
    have h2 := congrArg Complex.im (coTubeFun_injective h1).1
    linarith [pushBandParam_snd_im_pos k hp hx, hopfBandParam_snd_im_nonpos k hq]
  · have hp' : p = (1, p.2) := Prod.ext hx rfl
    rw [hp', pushBand_one] at h
    exact pushOff_zero_ne_hopfBand k _ hq h

/-- The second band misses the second circle of the complex Hopf link. -/
theorem pushBand_notMem_range_one (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    pushBand k p ∉ Set.range (complexHopf 1) := by
  rintro ⟨t, ht⟩
  have h1 : coTubeFun (t, 0) = coTubeFun (pushBandParam k p) :=
    (coe_complexHopf_one_eq_coTubeFun t).symm.trans (congrArg Subtype.val ht)
  have h3 := congrArg norm (coTubeFun_injective h1).1
  rw [norm_pushBandParam_snd k hp, norm_zero] at h3
  linarith [pushBandRadius_pos hp]

/-- The second band misses the parallel of the first circle of the complex Hopf link. -/
theorem pushBand_notMem_range_parallel (k : ℤ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    pushBand k p ∉ Set.range ((hopfTube k).parallel 0 0) := by
  rintro ⟨t, ht⟩
  have h1 : tubeFun k (t, 1) = coTubeFun (pushBandParam k p) :=
    (coe_parallel_hopfTube k t).symm.trans (congrArg Subtype.val ht)
  have h2 := norm_eq_one_of_tubeFun_eq_coTubeFun h1 (by simp)
  rw [norm_pushBandParam_snd k hp] at h2
  have hx : p.1 = 1 := by
    apply pushBandRadius_injective
    rw [h2]
    unfold pushBandRadius
    ring
  have hp' : p = (1, p.2) := Prod.ext hx rfl
  rw [hp', pushBand_one] at ht
  have h3 : hopfTube k 0 (t, 1) = hopfTube k 0 (π - π * p.2, -1) := ht
  have h4 := ((hopfTube k).injective h3).2.1
  norm_num at h4

/-- The band sum of the two push-offs misses the first band. -/
theorem pushSlideKnot_notMem_hopfBand (k : ℤ) (u : ℝ) :
    pushSlideKnot k 0 u ∉ hopfBand k '' Set.Icc 0 1 := by
  rintro ⟨q, hq, hqe⟩
  have hsub := (isBandSum_pushSlideKnot k).2.2.1
  rw [carrier_knot, carrier_knot, carrier_knot] at hsub
  rcases hsub ⟨u, rfl⟩ with (⟨t, ht⟩ | ⟨p, hp, hpe⟩) | ⟨t, ht⟩
  · exact pushOff_one_ne_hopfBand k t hq (ht.trans hqe.symm)
  · exact pushBand_ne_hopfBand k hp hq (hpe.trans hqe.symm)
  · exact pushOff_zero_ne_hopfBand k t hq (ht.trans hqe.symm)

/-- The circle that has been slid and the band sum of the two push-offs are disjoint. -/
theorem disjoint_hopfSlide_pushSlideKnot (k : ℤ) :
    Disjoint ((hopfSlide k).component 1).carrier (pushSlideKnot k).carrier := by
  have h := (isBandSum_hopfSlide k).2.2.1
  have h' := (isBandSum_pushSlideKnot k).2.2.1
  rw [carrier_knot, carrier_knot, carrier_knot] at h h'
  rw [carrier_knot, carrier_knot]
  exact disjoint_bandSum_pushOff (hopfTube k) (i := 1) (j := 0) (by decide) Complex.I_ne_zero
    (by norm_num) h h' (pushSlideKnot_notMem_hopfBand k)
    (fun p hp => pushBand_notMem_range_one k (mem_unitSquare.1 hp).1.1)
    (fun p hp => pushBand_notMem_range_parallel k (mem_unitSquare.1 hp).1.1)

/-- The link formed by the second circle of the complex Hopf link after it has been slid over
the first one, the component `0`, and the band sum `pushSlideKnot k` of the two push-offs, the
component `1`. -/
def hopfSlidePair (k : ℤ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Knot.Link.ofKnots ![(hopfSlide k).component 1, pushSlideKnot k] (by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact disjoint_hopfSlide_pushSlideKnot k
    · exact (disjoint_hopfSlide_pushSlideKnot k).symm
    · exact absurd rfl hab)

/-- The component `0` of the link `hopfSlidePair k` is the circle that has been slid. -/
theorem hopfSlidePair_component_zero (k : ℤ) :
    (hopfSlidePair k).component 0 = (hopfSlide k).component 1 :=
  Knot.Link.ext fun _ _ => rfl

/-- The component `1` of the link `hopfSlidePair k` is the band sum of the two push-offs. -/
theorem hopfSlidePair_component_one (k : ℤ) : (hopfSlidePair k).component 1 = pushSlideKnot k :=
  Knot.Link.ext fun _ _ => rfl

/-- At every common point of the band sum of the two push-offs and the push-off of the second
circle their velocities are positively proportional. -/
theorem pushSlideKnot_codirected_left (k : ℤ) (s t : ℝ)
    (hst : pushSlideKnot k 0 s = (hopfTube k).pushOff 1 Complex.I 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (pushSlideKnot k 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((hopfTube k).pushOff 1 Complex.I 0) t (1 : ℝ) :=
  bandSumKnot_codirected_left (isBand_pushBand k) (disjoint_pushOff k) (pushBand_zero k)
    (pushBand_one k) s t hst

/-- At every common point of the band sum of the two push-offs and the push-off of the first
circle their velocities are positively proportional. -/
theorem pushSlideKnot_codirected_right (k : ℤ) (s t : ℝ)
    (hst : pushSlideKnot k 0 s = (hopfTube k).pushOff 0 (-1) 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (pushSlideKnot k 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((hopfTube k).pushOff 0 (-1) 0) t (1 : ℝ) :=
  bandSumKnot_codirected_right (isBand_pushBand k) (disjoint_pushOff k) (pushBand_zero k)
    (pushBand_one k) s t hst

end Kirby

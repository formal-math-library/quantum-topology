/-
A handle slide in the complex Hopf link: the second circle slides over the first one.
-/
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.HopfBand
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.SpherePlaneRotation

/-!
# Sliding one circle of the complex Hopf link over the other

The complex Hopf link of the 3-sphere has the components `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})`.
With respect to the tube `Kirby.hopfTube k` the parallel of the first component is the curve
`t ↦ (e^{it}, e^{ikt}) / √2`, which has linking number `k` with the first component, and
`Kirby.hopfBand k` is a band from the second component to this parallel.  Replacing the second
component by the band sum gives the link `Kirby.hopfSlide k`: the second component has been slid
over the first one, which carries the framing `k`.

All statements are about the link with its orientations kept, `complexHopf.reorient fun _ => false`,
and the tube `Kirby.hopfTube' k` of that link, in the form in which a handle slide asks for them.

## Main definitions and results

* `Kirby.hopfTube' k`: the tube `hopfTube k`, as a tube of `complexHopf.reorient fun _ => false`.
* `Kirby.sphereLinkingNumber_corePair_hopfTube'`: the first component and its parallel have
  linking number `k`.
* `Kirby.hopfSlide k`: the link after the slide.
* `Kirby.hopfSlide_zero`: the first component is not changed.
* `Kirby.isBandSum_hopfSlide`: the new second component is a band sum of the second component
  and the parallel of the first one.
* `Kirby.hopfSlide_codirected_left`, `Kirby.hopfSlide_codirected_right`: it runs along both in
  their own direction.
* `Kirby.isotopic_hopfSlide_zero`: the slide over the first circle with framing `0` is undone by
  an isotopy: `hopfSlide 0` is isotopic to the complex Hopf link.  In the tube around the second
  circle the circle that has been slid is the curve `α ↦ (πy(1 - x), x e^{-iπy})`, for the point
  `(x, y)` of the stadium curve; the isotopy `Kirby.unslideFun` shrinks its disc coordinate to
  `0` while the term `(1 - u)·π(x - y)/2` is added to its circle coordinate, so that at the end
  it runs once around the core.
* `Kirby.hopfSlideMirror`: the slide along the mirror image `Kirby.hopfBandMirror` of the band
  `hopfBand 0` under the conjugation of the second complex coordinate; the second circle is
  reversed there, so this is the slide with the other sign.
* `Kirby.isotopic_hopfSlideMirror`: it is undone by an isotopy as well.
* `Kirby.isotopic_reindex_swap_complexHopf`: the complex Hopf link is isotopic to itself with its
  two circles exchanged, the exchange `(z, w) ↦ (w, z)` being a product of rotations
  (`Kirby.isotopic_rotate_swapPairs`).
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Real

noncomputable section

namespace Kirby

/-- The tube `hopfTube k` of the complex Hopf link, as a tube of the complex Hopf link with the
orientations of both components kept. -/
def hopfTube' (k : ℤ) : Knot.Tube (complexHopf.reorient fun _ => false) :=
  (hopfTube k).reorientFalse

/-- The first component of the complex Hopf link and its parallel with respect to the tube
`hopfTube' k` are the great circle and its parallel with respect to the `k` times twisted tube of
`Knot.SphereTube`. -/
theorem corePair_hopfTube' (k : ℤ) : (hopfTube' k).corePair 0 = (tube k).corePair 0 := by
  rw [← corePair_hopfTube]
  rfl

/-- The first component of the complex Hopf link and its parallel with respect to the tube
`hopfTube' k` have linking number `k`: the tube is adapted to the framing `k`. -/
theorem sphereLinkingNumber_corePair_hopfTube' (k : ℤ) :
    ((hopfTube' k).corePair 0).sphereLinkingNumber 0 1 = k := by
  rw [corePair_hopfTube', sphereLinkingNumber_corePair_tube]

/-- The chart `hopfBand k` is a band between the second component of the complex Hopf link and
the parallel of the first component with respect to the tube `hopfTube' k`. -/
theorem isBand_hopfBand' (k : ℤ) :
    IsBand (hopfBand k) ((complexHopf.reorient fun _ => false).component 1)
      ((hopfTube' k).parallel 0) :=
  isBand_hopfBand k

/-- The side `x = 0` of the band runs along the second component. -/
theorem hopfBand_zero' (k : ℤ) (y : ℝ) :
    hopfBand k (0, y) = (complexHopf.reorient fun _ => false) 1 (π * y) :=
  hopfBand_zero k y

/-- The side `x = 1` of the band runs backwards along the parallel of the first component. -/
theorem hopfBand_one' (k : ℤ) (y : ℝ) : hopfBand k (1, y) = hopfTube' k 0 (0 - π * y, 1) :=
  hopfBand_one k y

/-- The band misses every component of the complex Hopf link other than the second one. -/
theorem hopfBand_notMem_range_of_ne (k : ℤ) (p : ℝ × ℝ) (l : Fin 2) (hl : l ≠ 1) :
    hopfBand k p ∉ Set.range (complexHopf l) := by
  have h0 : l = 0 := by omega
  rw [h0]
  exact hopfBand_notMem_range k p

/-- The complex Hopf link after its second component has been slid over the first one along the
band `hopfBand k`: the second component is replaced by its band sum with the parallel
`t ↦ (e^{it}, e^{ikt}) / √2` of the first component. -/
def hopfSlide (k : ℤ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  slideLink complexHopf (fun _ => false) (hopfTube' k) 1 0 (hopfBand k) 0 (isBand_hopfBand' k)
    (hopfBand_zero' k) (hopfBand_one' k) fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl

/-- The point at the parameter `α` of the circle that has been slid. -/
theorem hopfSlide_one_apply (k : ℤ) (α : ℝ) : hopfSlide k 1 α = hopfBand k (stadiumPath α) := by
  unfold hopfSlide slideLink
  rw [Knot.Link.replaceComponent_self]
  rfl

/-- The first component of the complex Hopf link is not changed by the slide. -/
theorem hopfSlide_zero (k : ℤ) : hopfSlide k 0 = complexHopf 0 :=
  slideLink_of_ne complexHopf (fun _ => false) (hopfTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand' k) (hopfBand_zero' k) (hopfBand_one' k)
    (fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl) (by decide)

/-- The second component after the slide is a band sum of the second component of the complex
Hopf link and the parallel of the first one, along the band `hopfBand k`. -/
theorem isBandSum_hopfSlide (k : ℤ) :
    IsBandSum (hopfBand k) ((complexHopf.reorient fun _ => false).component 1)
      ((hopfTube' k).parallel 0) ((hopfSlide k).component 1) :=
  isBandSum_slideLink complexHopf (fun _ => false) (hopfTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand' k) (hopfBand_zero' k) (hopfBand_one' k)
    fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl

/-- At every common point of the second component after the slide and the second component of
the complex Hopf link their velocities are positively proportional. -/
theorem hopfSlide_codirected_left (k : ℤ) (s t : ℝ)
    (hst : (hopfSlide k).component 1 0 s = (complexHopf.reorient fun _ => false).component 1 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((hopfSlide k).component 1 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((complexHopf.reorient fun _ => false).component 1 0) t (1 : ℝ) :=
  slideLink_codirected_left complexHopf (fun _ => false) (hopfTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand' k) (hopfBand_zero' k) (hopfBand_one' k)
    (fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl) s t hst

/-- At every common point of the second component after the slide and the parallel of the first
component of the complex Hopf link their velocities are positively proportional. -/
theorem hopfSlide_codirected_right (k : ℤ) (s t : ℝ)
    (hst : (hopfSlide k).component 1 0 s = (hopfTube' k).parallel 0 0 t) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((hopfSlide k).component 1 0) s (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((hopfTube' k).parallel 0 0) t (1 : ℝ) :=
  slideLink_codirected_right complexHopf (fun _ => false) (hopfTube' k) 1 0 (hopfBand k) 0
    (isBand_hopfBand' k) (hopfBand_zero' k) (hopfBand_one' k)
    (fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl) s t hst

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `√2` maps the open unit disc into
itself. -/
theorem norm_univBall_sqrt_two_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w‖ < 1 := by
  have h : (0 : ℝ) < √2 := by positivity
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) (√2) h)
        (OpenPartialHomeomorph.univUnitBall w) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos h]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [vadd_eq_add, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos h, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : 0 < √(1 + ‖w‖ ^ 2) := by positivity
  have h2 : √2 * ‖w‖ < √(1 + ‖w‖ ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg w]
  rw [← mul_assoc, mul_comm (√2), mul_assoc, inv_mul_lt_iff₀ h1]
  linarith

/-- The band of the complex Hopf link does not enter the open solid torus around the first
component: on the band the first complex coordinate is at most as long as the second one, in the
open solid torus it is longer. -/
theorem hopfBand_notMem_openTube (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    hopfBand k p ∉ hopfTube' k 0 '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have h1 : hopfTubeFun k 0 (t, w) = coTubeFun (hopfBandParam k p) := congrArg Subtype.val h
  rw [hopfTubeFun_zero] at h1
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w with hv
  have hvn : ‖v‖ < 1 := norm_univBall_sqrt_two_lt_one hw'
  have hz : (rho (t, v))⁻¹ = (rho (hopfBandParam k p))⁻¹ * |p.1| := by
    rw [← norm_zCoord_tubeFun k (t, v), h1, norm_zCoord_coTubeFun, norm_hopfBandParam_snd]
  have hwc : (rho (t, v))⁻¹ * ‖v‖ = (rho (hopfBandParam k p))⁻¹ := by
    rw [← norm_wCoord_tubeFun k (t, v), h1, norm_wCoord_coTubeFun]
  have hpos : 0 < (rho (hopfBandParam k p))⁻¹ := inv_pos.2 (rho_pos _)
  have h0 : (0 : ℝ) ≤ p.1 := hp.1.1
  have hp1 : |p.1| ≤ 1 := by
    rw [abs_of_nonneg h0]
    exact hp.2.1
  have h3 : (rho (hopfBandParam k p))⁻¹ * (|p.1| * ‖v‖) = (rho (hopfBandParam k p))⁻¹ := by
    rw [← mul_assoc, ← hz, hwc]
  have h4 : |p.1| * ‖v‖ < 1 := by nlinarith [norm_nonneg v, abs_nonneg p.1]
  nlinarith

/-! ### Undoing the slide over a circle with framing `0` by an isotopy -/

/-- The disc coordinate, in the tube `coTubeFun` of the second circle of the complex Hopf link, of
the circle that has been slid over the first circle along the band `hopfBand 0`:
`α ↦ x e^{-iπy}` for the point `(x, y)` of the stadium curve. -/
def slideDisc (α : ℝ) : ℂ :=
  (stadiumX α : ℂ) * Complex.exp ((-(π * stadiumY α) : ℝ) * Complex.I)

theorem contDiff_slideDisc : ContDiff ℝ ∞ slideDisc := by
  have h : ContDiff ℝ ∞ fun α : ℝ => (hopfBandParam 0 (stadiumX α, stadiumY α)).2 :=
    contDiff_snd.comp ((contDiff_hopfBandParam 0).comp (contDiff_stadiumX.prodMk contDiff_stadiumY))
  exact h

theorem norm_slideDisc (α : ℝ) : ‖slideDisc α‖ = stadiumX α := by
  unfold slideDisc
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (stadiumX_nonneg α)]

theorem slideDisc_add_two_pi (α : ℝ) : slideDisc (α + 2 * π) = slideDisc α := by
  unfold slideDisc
  rw [stadiumX_add_two_pi, stadiumY_add_two_pi]

/-- The velocity of the disc coordinate. -/
theorem hasDerivAt_slideDisc (α : ℝ) :
    HasDerivAt slideDisc
      (Complex.exp ((-(π * stadiumY α) : ℝ) * Complex.I) *
        (((deriv stadiumX α : ℝ) : ℂ) -
          ((π * stadiumX α * deriv stadiumY α : ℝ) : ℂ) * Complex.I)) α := by
  have hX : HasDerivAt stadiumX (deriv stadiumX α) α :=
    (contDiff_stadiumX.differentiable (by simp) α).hasDerivAt
  have hY : HasDerivAt stadiumY (deriv stadiumY α) α :=
    (contDiff_stadiumY.differentiable (by simp) α).hasDerivAt
  have h3 : HasDerivAt (fun α : ℝ => -(π * stadiumY α)) (-(π * deriv stadiumY α)) α :=
    (hY.const_mul π).neg
  have h4 : HasDerivAt (fun α : ℝ => Complex.exp ((-(π * stadiumY α) : ℝ) * Complex.I))
      ((-(π * deriv stadiumY α)) •
        (Complex.exp ((-(π * stadiumY α) : ℝ) * Complex.I) * Complex.I)) α :=
    HasDerivAt.scomp (g₁ := fun θ : ℝ => Complex.exp (θ * Complex.I)) α
      (Knot.Tube.hasDerivAt_cexp_mul_I (-(π * stadiumY α))) h3
  have h5 : HasDerivAt slideDisc _ α := hX.ofReal_comp.mul h4
  refine h5.congr_deriv ?_
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Where the velocity of the disc coordinate vanishes, the stadium curve lies on the line
`x = 0` and its first coordinate is stationary. -/
theorem stadium_of_deriv_slideDisc_eq_zero {α : ℝ} (h : deriv slideDisc α = 0) :
    deriv stadiumX α = 0 ∧ stadiumX α = 0 := by
  rw [(hasDerivAt_slideDisc α).deriv] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
  have hre : deriv stadiumX α = 0 := by simpa using congrArg Complex.re h1
  have him : π * stadiumX α * deriv stadiumY α = 0 := by simpa using congrArg Complex.im h1
  refine ⟨hre, ?_⟩
  have hY : deriv stadiumY α ≠ 0 := (stadium_deriv_ne_zero α).resolve_left (not_not.2 hre)
  have h2 : π * stadiumX α = 0 := (mul_eq_zero.1 him).resolve_right hY
  exact (mul_eq_zero.1 h2).resolve_left pi_ne_zero

/-- The circle coordinate of the isotopy that undoes the slide, lifted to the real line: at
`u = 1` it is a lift `πy(1 - x) + 2π·(number of turns)` of the circle coordinate of the circle
that has been slid, and the term `(1 - u)·π(x - y)/2` makes it strictly increasing at `u = 0`. -/
def unslideAngle (u α : ℝ) : ℝ :=
  π * stadiumY α * (1 - stadiumX α) + 2 * π * stadiumStep α +
    (1 - u) * (π / 2 * (stadiumX α - stadiumY α))

theorem unslideAngle_add_two_pi (u α : ℝ) :
    unslideAngle u (α + 2 * π) = unslideAngle u α + 2 * π := by
  unfold unslideAngle
  rw [stadiumX_add_two_pi, stadiumY_add_two_pi, stadiumStep_add_two_pi]
  ring

theorem hasDerivAt_unslideAngle (u α : ℝ) :
    HasDerivAt (unslideAngle u)
      (π * (deriv stadiumY α * (1 - stadiumX α) - stadiumY α * deriv stadiumX α) +
        2 * π * deriv stadiumStep α +
        (1 - u) * (π / 2 * (deriv stadiumX α - deriv stadiumY α))) α := by
  have hX : HasDerivAt stadiumX (deriv stadiumX α) α :=
    (contDiff_stadiumX.differentiable (by simp) α).hasDerivAt
  have hY : HasDerivAt stadiumY (deriv stadiumY α) α :=
    (contDiff_stadiumY.differentiable (by simp) α).hasDerivAt
  have hS : HasDerivAt stadiumStep (deriv stadiumStep α) α :=
    (contDiff_stadiumStep.differentiable (by simp) α).hasDerivAt
  have h1 : HasDerivAt (fun α => π * stadiumY α * (1 - stadiumX α))
      (π * (deriv stadiumY α * (1 - stadiumX α) - stadiumY α * deriv stadiumX α)) α :=
    ((hY.const_mul π).mul (hX.const_sub 1)).congr_deriv (by ring)
  have h2 := hS.const_mul (2 * π)
  have h3 := ((hX.sub hY).const_mul (π / 2)).const_mul (1 - u)
  exact (h1.add h2).add h3

/-- At `u = 0` the circle coordinate is strictly increasing. -/
theorem deriv_unslideAngle_zero_pos (α : ℝ) : 0 < deriv (unslideAngle 0) α := by
  rw [(hasDerivAt_unslideAngle 0 α).deriv, (hasDerivAt_stadiumY α).deriv]
  have hpi := pi_pos
  have h0 := sqrt_two_pos
  have hYb := stadiumY_mem_Ioo α
  have hP : 0 ≤ (1 - 2 * stadiumX α) * (cos α / √2) ∧
      (cos α ≠ 0 → 0 < (1 - 2 * stadiumX α) * (cos α / √2)) := by
    have e : (1 - 2 * stadiumX α) * (cos α / √2) = (1 - 2 * stadiumX α) * cos α / √2 := by ring
    rw [e]
    by_cases hc : cos α = 0
    · exact ⟨by rw [hc]; simp, fun h => absurd hc h⟩
    · exact ⟨(div_pos (stadium_mul_cos_pos hc) h0).le, fun _ => div_pos (stadium_mul_cos_pos hc) h0⟩
  rcases le_total 0 (sin α) with hs | hs
  · rw [(hasDerivAt_stadiumStep_of_nonneg hs).deriv]
    have e : π * (cos α / √2 * (1 - stadiumX α) - stadiumY α * deriv stadiumX α) +
        2 * π * deriv stadiumX α + (1 - 0) * (π / 2 * (deriv stadiumX α - cos α / √2)) =
        π / 2 * ((1 - 2 * stadiumX α) * (cos α / √2) +
          deriv stadiumX α * (5 - 2 * stadiumY α)) := by ring
    rw [e]
    refine mul_pos (by positivity) ?_
    have hX' := deriv_stadiumX_nonneg hs
    by_cases hc : cos α = 0
    · have h1 := sin_sq_add_cos_sq α
      rw [hc] at h1
      have hs1 : sin α = 1 := le_antisymm (sin_le_one α) (by nlinarith)
      rw [(hasDerivAt_stadiumX hc).deriv, hs1, hc]
      simp only [zero_div, mul_zero, zero_add, mul_one]
      exact mul_pos h0 (by linarith [hYb.2])
    · have := hP.2 hc
      nlinarith [mul_nonneg hX' (by linarith [hYb.2] : (0 : ℝ) ≤ 5 - 2 * stadiumY α)]
  · rw [(hasDerivAt_stadiumStep_of_nonpos hs).deriv]
    have e : π * (cos α / √2 * (1 - stadiumX α) - stadiumY α * deriv stadiumX α) +
        2 * π * 0 + (1 - 0) * (π / 2 * (deriv stadiumX α - cos α / √2)) =
        π / 2 * ((1 - 2 * stadiumX α) * (cos α / √2) +
          (-deriv stadiumX α) * (2 * stadiumY α - 1)) := by ring
    rw [e]
    refine mul_pos (by positivity) ?_
    have hX' := deriv_stadiumX_nonpos hs
    by_cases hc : cos α = 0
    · have h1 := sin_sq_add_cos_sq α
      rw [hc] at h1
      have hs1 : sin α = -1 := le_antisymm (by nlinarith) (neg_one_le_sin α)
      rw [(hasDerivAt_stadiumX hc).deriv, hs1, hc]
      simp only [zero_div, mul_zero, zero_add, mul_neg, mul_one, neg_neg]
      exact mul_pos h0 (by linarith [hYb.1])
    · have := hP.2 hc
      nlinarith [mul_nonneg (neg_nonneg.2 hX') (by linarith [hYb.1] : (0 : ℝ) ≤ 2 * stadiumY α - 1)]

/-- Where the stadium curve lies on the line `x = 0` with stationary first coordinate, the
velocity of the circle coordinate is that of `π(1 + u)y/2`. -/
theorem deriv_unslideAngle_of_stadiumX_eq_zero {u α : ℝ} (hX : stadiumX α = 0)
    (hX' : deriv stadiumX α = 0) :
    deriv (unslideAngle u) α = π * deriv stadiumY α * (1 + u) / 2 := by
  have hS : deriv stadiumStep α = 0 := by
    rcases le_total 0 (sin α) with h | h
    · rw [(hasDerivAt_stadiumStep_of_nonneg h).deriv, hX']
    · exact (hasDerivAt_stadiumStep_of_nonpos h).deriv
  rw [(hasDerivAt_unslideAngle u α).deriv, hX, hX', hS]
  ring

/-- The isotopy that undoes the slide of the second circle of the complex Hopf link over the
first circle with framing `0`, as a map into `ℝ⁴`: in the tube `coTubeFun` of the second circle
the circle that has been slid is pulled into the core, `u` running from `1` to `0`. -/
def unslideFun (u α : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  coTubeFun (unslideAngle u α, (u : ℂ) * slideDisc α)

theorem contDiff_unslideFun : ContDiff ℝ ∞ fun p : ℝ × ℝ => unslideFun p.1 p.2 := by
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => stadiumX p.2 := contDiff_stadiumX.comp contDiff_snd
  have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => stadiumY p.2 := contDiff_stadiumY.comp contDiff_snd
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => stadiumStep p.2 :=
    contDiff_stadiumStep.comp contDiff_snd
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => unslideAngle p.1 p.2 := by
    unfold unslideAngle
    exact (((contDiff_const.mul hY).mul (contDiff_const.sub hX)).add (contDiff_const.mul hS)).add
      ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul (hX.sub hY)))
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) * slideDisc p.2 :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_slideDisc.comp contDiff_snd)
  exact contDiff_coTubeFun.comp (hA.prodMk hD)

theorem contDiff_unslideFun_right (u : ℝ) : ContDiff ℝ ∞ (unslideFun u) := by
  have h : ContDiff ℝ ∞ fun α : ℝ => (u, α) := contDiff_const.prodMk contDiff_id
  have h2 : ContDiff ℝ ∞ ((fun p : ℝ × ℝ => unslideFun p.1 p.2) ∘ fun α : ℝ => (u, α)) :=
    contDiff_unslideFun.comp h
  exact h2

theorem unslideFun_mem_sphere (u α : ℝ) :
    unslideFun u α ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  coTubeFun_mem_sphere _

theorem unslideFun_add_two_pi (u α : ℝ) : unslideFun u (α + 2 * π) = unslideFun u α := by
  unfold unslideFun
  rw [unslideAngle_add_two_pi, slideDisc_add_two_pi, coTubeFun_add_two_pi]

/-- Every stage of the isotopy has nowhere vanishing velocity. -/
theorem deriv_unslideFun_ne_zero {u : ℝ} (hu : 0 ≤ u) (α : ℝ) : deriv (unslideFun u) α ≠ 0 := by
  have hA : HasDerivAt (unslideAngle u) (deriv (unslideAngle u) α) α :=
    (hasDerivAt_unslideAngle u α).differentiableAt.hasDerivAt
  have hD : HasDerivAt (fun α => (u : ℂ) * slideDisc α) ((u : ℂ) * deriv slideDisc α) α :=
    ((contDiff_slideDisc.differentiable (by simp) α).hasDerivAt).const_mul (u : ℂ)
  have hp : HasDerivAt (fun α => (unslideAngle u α, (u : ℂ) * slideDisc α))
      (deriv (unslideAngle u) α, (u : ℂ) * deriv slideDisc α) α := hA.prodMk hD
  have hT : HasFDerivAt coTubeFun
      (fderiv ℝ coTubeFun (unslideAngle u α, (u : ℂ) * slideDisc α))
      (unslideAngle u α, (u : ℂ) * slideDisc α) :=
    ((contDiff_coTubeFun.differentiable (by simp)) _).hasFDerivAt
  have hc : HasDerivAt (unslideFun u)
      (fderiv ℝ coTubeFun (unslideAngle u α, (u : ℂ) * slideDisc α)
        (deriv (unslideAngle u) α, (u : ℂ) * deriv slideDisc α)) α :=
    hT.comp_hasDerivAt α hp
  rw [hc.deriv]
  intro h0
  have h1 : ((deriv (unslideAngle u) α, (u : ℂ) * deriv slideDisc α) : ℝ × ℂ) = 0 :=
    fderiv_coTubeFun_injective _ (by rw [h0, map_zero])
  have ha : deriv (unslideAngle u) α = 0 := congrArg Prod.fst h1
  have hb : (u : ℂ) * deriv slideDisc α = 0 := congrArg Prod.snd h1
  rcases hu.eq_or_lt with rfl | hpos
  · exact (deriv_unslideAngle_zero_pos α).ne' ha
  · have hd : deriv slideDisc α = 0 :=
      (mul_eq_zero.1 hb).resolve_left (by exact_mod_cast hpos.ne')
    obtain ⟨hX', hX⟩ := stadium_of_deriv_slideDisc_eq_zero hd
    rw [deriv_unslideAngle_of_stadiumX_eq_zero hX hX'] at ha
    have hY : deriv stadiumY α ≠ 0 := (stadium_deriv_ne_zero α).resolve_left (not_not.2 hX')
    have h2 : π * deriv stadiumY α * (1 + u) ≠ 0 :=
      mul_ne_zero (mul_ne_zero pi_ne_zero hY) (by linarith)
    exact h2 (by linarith)

/-- On the line `x = 0` the number of turns of the stadium curve is an integer. -/
theorem stadiumStep_of_stadiumX_eq_zero {α : ℝ} (h : stadiumX α = 0) :
    stadiumStep α = ⌊(α + π) / (2 * π)⌋ := by
  unfold stadiumStep
  rw [h, ite_self, add_zero]

/-- Every stage of the isotopy is injective modulo `2π`. -/
theorem unslideFun_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {α β : ℝ}
    (h : unslideFun u α = unslideFun u β) : ∃ k : ℤ, α - β = k * (2 * π) := by
  have hpi := pi_pos
  obtain ⟨h1, m, hm⟩ := coTubeFun_injective h
  simp only at h1 hm
  rcases hu.1.eq_or_lt with rfl | hpos
  · -- at `u = 0` the circle coordinate is strictly increasing
    have hmono : StrictMono (unslideAngle 0) := strictMono_of_deriv_pos deriv_unslideAngle_zero_pos
    have hs : unslideAngle 0 α = unslideAngle 0 (β + m * (2 * π)) := by
      rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi (unslideAngle_add_two_pi 0)]
      linarith
    exact ⟨m, by linarith [hmono.injective hs]⟩
  · have hd : slideDisc α = slideDisc β :=
      mul_left_cancel₀ (by exact_mod_cast hpos.ne' : (u : ℂ) ≠ 0) h1
    have hx : stadiumX α = stadiumX β := by
      rw [← norm_slideDisc α, ← norm_slideDisc β, hd]
    have hYa := stadiumY_mem_Ioo α
    have hYb := stadiumY_mem_Ioo β
    have hy : stadiumY α = stadiumY β := by
      rcases (stadiumX_nonneg α).eq_or_lt with h0 | h0
      · -- both points lie on the line `x = 0`
        have h0' : stadiumX β = 0 := by rw [← hx, ← h0]
        have ha := stadiumX_eq_zero_iff.1 h0.symm
        have hb := stadiumX_eq_zero_iff.1 h0'
        have hIa := stadiumY_mem_Icc (α := α) (by nlinarith)
        have hIb := stadiumY_mem_Icc (α := β) (by nlinarith)
        unfold unslideAngle at hm
        rw [← h0, h0', stadiumStep_of_stadiumX_eq_zero h0.symm,
          stadiumStep_of_stadiumX_eq_zero h0'] at hm
        set na : ℤ := ⌊(α + π) / (2 * π)⌋
        set nb : ℤ := ⌊(β + π) / (2 * π)⌋
        have h3 : π * ((1 + u) / 2 * (stadiumY α - stadiumY β)) =
            π * (((m - na + nb : ℤ) : ℝ) * 2) := by
          push_cast
          linarith
        have h4 : (1 + u) / 2 * (stadiumY α - stadiumY β) = ((m - na + nb : ℤ) : ℝ) * 2 :=
          mul_left_cancel₀ hpi.ne' h3
        have hu2 : (1 + u) / 2 ≤ 1 := by linarith [hu.2]
        have hu3 : 0 < (1 + u) / 2 := by linarith
        have h5 : m - na + nb = 0 :=
          int_eq_zero_of_two_mul h4 (by nlinarith [hIa.1, hIa.2, hIb.1, hIb.2])
            (by nlinarith [hIa.1, hIa.2, hIb.1, hIb.2])
        rw [h5] at h4
        simp only [Int.cast_zero, zero_mul] at h4
        have := (mul_eq_zero.1 h4).resolve_left hu3.ne'
        linarith
      · unfold slideDisc at hd
        rw [hx] at hd
        have hx0 : ((stadiumX β : ℝ) : ℂ) ≠ 0 := by
          rw [← hx]
          exact_mod_cast h0.ne'
        have h2 := mul_left_cancel₀ hx0 hd
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
        have h3 : ((-(π * stadiumY α) : ℝ) : ℂ) * Complex.I =
            ((-(π * stadiumY β) + n * (2 * π) : ℝ) : ℂ) * Complex.I := by
          rw [hn]
          push_cast
          ring
        have h4 : -(π * stadiumY α) = -(π * stadiumY β) + n * (2 * π) := by
          exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
        have h4' : π * (stadiumY β - stadiumY α) = π * (n * 2) := by linarith
        have h4'' : stadiumY β - stadiumY α = n * 2 := mul_left_cancel₀ hpi.ne' h4'
        have h5 : (n : ℝ) < 1 := by linarith [hYa.1, hYb.2]
        have h6 : (-1 : ℝ) < n := by linarith [hYa.2, hYb.1]
        have h7 : n = 0 := by
          have h8 : n < 1 := by exact_mod_cast h5
          have h9 : -1 < n := by exact_mod_cast h6
          omega
        rw [h7] at h4''
        simp only [Int.cast_zero, zero_mul] at h4''
        linarith
    exact stadium_injective hx hy

/-- No stage of the isotopy meets the first circle of the complex Hopf link. -/
theorem unslideFun_ne_complexHopf_zero (u α t : ℝ) :
    unslideFun u α ≠ ((complexHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) := by
  intro h
  rw [coe_complexHopf_zero] at h
  have h2 : ‖wCoord (unslideFun u α)‖ = 0 := by
    rw [h]
    simp [wCoord]
    rfl
  unfold unslideFun at h2
  rw [norm_wCoord_coTubeFun] at h2
  exact (inv_pos.2 (rho_pos _)).ne' h2

/-- The stage `u` of the isotopy that undoes the slide, as a knot in the 3-sphere. -/
def unslideKnot (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ := Set.codRestrict (unslideFun u) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (unslideFun_mem_sphere u)
  contMDiff' _ :=
    contMDiff_codRestrict_sphere (contDiff_unslideFun_right u) (unslideFun_mem_sphere u)
  periodic' _ α := Subtype.ext (unslideFun_add_two_pi u α)
  mfderiv_ne_zero' _ α := by
    have hinj := mfderiv_codRestrict_sphere_injective (contDiff_unslideFun_right u)
      (unslideFun_mem_sphere u) α (fun v w hvw => by
        rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hvw
        have h2 : (v - w) • deriv (unslideFun u) α = 0 := by rw [sub_smul, hvw, sub_self]
        have h3 := (smul_eq_zero.1 h2).resolve_right (deriv_unslideFun_ne_zero hu.1 α)
        linarith)
    intro h0
    have e1 := DFunLike.congr_fun h0 (1 : ℝ)
    have e0 := DFunLike.congr_fun h0 (0 : ℝ)
    have h1 : (1 : ℝ) = 0 := hinj (e1.trans e0.symm)
    exact one_ne_zero h1
  injective' _ _ s t h := ⟨Subsingleton.elim _ _, unslideFun_injective hu (congrArg Subtype.val h)⟩

/-- The stage `u` of the isotopy that undoes the slide: the first circle of the complex Hopf link
together with the stage `u` of the circle that has been slid. -/
def unslideLink (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  complexHopf.replaceComponent 1 (unslideKnot u hu) fun k hk s t h => by
    have h0 : k = 0 := by omega
    subst h0
    exact unslideFun_ne_complexHopf_zero u s t (congrArg Subtype.val h)

theorem unslideLink_zero (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unslideLink u hu 0 = complexHopf 0 :=
  Knot.Link.replaceComponent_of_ne complexHopf _ _ (by decide)

theorem coe_unslideLink_one (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) :
    ((unslideLink u hu 1 α : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = unslideFun u α := by
  unfold unslideLink
  rw [Knot.Link.replaceComponent_self]
  rfl

/-- The point of `ℝ⁴` at the parameter `t` of the second circle of the complex Hopf link, in the
tube of that circle. -/
theorem coe_complexHopf_one_eq_coTubeFun (t : ℝ) :
    ((complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (t, 0) := by
  change hopfTubeFun 0 1 (t, 0) = _
  rw [hopfTubeFun_one]
  simp only [OpenPartialHomeomorph.univBall_apply_zero]

/-- The point of `ℝ⁴` at the parameter `α` of the circle that has been slid over the first circle
with framing `0`. -/
theorem coe_hopfSlide_zero_one (α : ℝ) :
    ((hopfSlide 0 1 α : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      unslideFun 1 α := by
  rw [hopfSlide_one_apply, coe_hopfBand]
  have hper : ∀ (w : ℂ) (t : ℝ) (m : ℤ), coTubeFun (t + m * (2 * π), w) = coTubeFun (t, w) := by
    intro w t m
    have hp : Function.Periodic (fun t : ℝ => coTubeFun (t, w)) (2 * π) := fun t =>
      coTubeFun_add_two_pi t w
    exact (hp.int_mul m) t
  unfold unslideFun unslideAngle slideDisc stadiumStep hopfBandParam stadiumPath stadiumShift
  simp only [Int.cast_zero, zero_add, one_mul, sub_self, zero_mul, add_zero, Complex.ofReal_one]
  by_cases hs : 0 < sin α
  · simp only [hs, if_true]
    have e1 : π * stadiumY α * (1 - stadiumX α) +
        2 * π * ((⌊(α + π) / (2 * π)⌋ : ℝ) + stadiumX α) =
        π * (stadiumY α - 2) * (1 - stadiumX α) +
          ((⌊(α + π) / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π) := by
      push_cast
      ring
    have e2 : Complex.exp ((-(π * (stadiumY α - 2)) : ℝ) * Complex.I) =
        Complex.exp ((-(π * stadiumY α) : ℝ) * Complex.I) := by
      have e3 : ((-(π * (stadiumY α - 2)) : ℝ) : ℂ) * Complex.I =
          ((-(π * stadiumY α) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
        push_cast
        ring
      rw [e3]
      exact Complex.exp_periodic _
    rw [e1, hper, e2]
  · simp only [hs, if_false, sub_zero, add_zero]
    have e1 : π * stadiumY α * (1 - stadiumX α) + 2 * π * (⌊(α + π) / (2 * π)⌋ : ℝ) =
        π * stadiumY α * (1 - stadiumX α) + ((⌊(α + π) / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) := by
      ring
    rw [e1, hper]

/-- **The slide over a circle with framing `0` is undone by an isotopy.**  The link obtained from
the complex Hopf link by sliding its second circle over the first one along the band
`hopfBand 0` is isotopic to the complex Hopf link, by an isotopy that does not move the first
circle: in the tube around the second circle, the circle that has been slid is pulled into the
core. -/
theorem isotopic_hopfSlide_zero : (hopfSlide 0).IsotopicB complexHopf := by
  classical
  set F : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 := fun u =>
    if h : u ∈ Set.Icc (0 : ℝ) 1 then unslideLink u h else complexHopf with hFdef
  have hFu : ∀ u (h : u ∈ Set.Icc (0 : ℝ) 1), F u = unslideLink u h := fun u h => dif_pos h
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (Set.codRestrict (fun p : ℝ × ℝ => unslideFun p.1 p.2)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) fun p => unslideFun_mem_sphere p.1 p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_codRestrict_sphere contDiff_unslideFun _
  have hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : ℝ × ℝ => F p.1 i p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h0 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => complexHopf 0 p.2 :=
        (complexHopf.contMDiff 0).comp contMDiff_snd
      refine h0.contMDiffOn.congr fun p hp => ?_
      simp only [hFu p.1 hp.1, unslideLink_zero]
    · refine hG.contMDiffOn.congr fun p hp => ?_
      apply Subtype.ext
      simp only [hFu p.1 hp.1]
      exact coe_unslideLink_one p.1 hp.1 p.2
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have h10 : (F 1).IsotopicB (F 0) :=
    Knot.Link.isotopic_of_contMDiffOn_family Set.ordConnected_Icc hF m1 m0
  have h1 : F 1 = hopfSlide 0 := by
    rw [hFu 1 m1]
    refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => Subtype.ext ?_⟩)
    · rw [unslideLink_zero, hopfSlide_zero]
    · rw [coe_unslideLink_one, coe_hopfSlide_zero_one]
  have h0 : complexHopf.IsotopicB (F 0) := by
    rw [hFu 0 m0]
    refine Knot.Link.isotopic_of_reparam (fun i => if i = 1 then unslideAngle 0 else id) ?_ ?_ ?_ ?_
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · simpa using contDiff_id
      · have h : ContDiff ℝ ∞ (unslideAngle 0) := by
          have hX := contDiff_stadiumX
          have hY := contDiff_stadiumY
          have hS := contDiff_stadiumStep
          unfold unslideAngle
          exact (((contDiff_const.mul hY).mul (contDiff_const.sub hX)).add
            (contDiff_const.mul hS)).add (contDiff_const.mul (contDiff_const.mul (hX.sub hY)))
        simpa using h
    · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
      · simp
      · simpa using deriv_unslideAngle_zero_pos t
    · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
      · simp
      · simpa using unslideAngle_add_two_pi 0 t
    · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => Subtype.ext ?_⟩
      · simp [unslideLink_zero]
      · rw [coe_unslideLink_one]
        simp only [if_true]
        rw [coe_complexHopf_one_eq_coTubeFun]
        unfold unslideFun
        simp
  rw [← h1]
  exact h10.trans h0.symm

/-! ### The mirror image of the slide -/

/-- The conjugation of the second complex coordinate fixes every point of the sphere whose last
coordinate vanishes. -/
theorem conjDiffeomorph_apply_of_eq_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0) : conjDiffeomorph x = x := by
  apply Subtype.ext
  rw [coe_conjDiffeomorph]
  ext i
  fin_cases i <;> simp [h]

/-- The conjugation of the second complex coordinate fixes every point of the first circle of the
complex Hopf link. -/
theorem conjDiffeomorph_complexHopf_zero (t : ℝ) :
    conjDiffeomorph (complexHopf 0 t) = complexHopf 0 t :=
  conjDiffeomorph_apply_of_eq_zero (by rw [coe_complexHopf_zero]; simp)

/-- The conjugation of the second complex coordinate reverses the second circle of the complex
Hopf link. -/
theorem conjDiffeomorph_complexHopf_one (t : ℝ) :
    conjDiffeomorph (complexHopf 1 t) = complexHopf 1 (-t) := by
  apply Subtype.ext
  rw [coe_conjDiffeomorph, coe_complexHopf_one, coe_complexHopf_one, cos_neg, sin_neg]
  ext i
  fin_cases i <;> simp

/-- The conjugation of the second complex coordinate fixes every point of the parallel
`t ↦ (e^{it}, 1) / √2` of the first circle of the complex Hopf link. -/
theorem conjDiffeomorph_hopfTube_zero_natCast (j : Fin 2) (t : ℝ) :
    conjDiffeomorph (hopfTube 0 0 (t, ((j : ℕ) : ℂ))) = hopfTube 0 0 (t, ((j : ℕ) : ℂ)) := by
  apply conjDiffeomorph_apply_of_eq_zero
  rw [coe_hopfTube_zero_natCast]
  simp [tubeFun, twist]

/-- The differential of the conjugation of the second complex coordinate is injective. -/
theorem mfderiv_conjDiffeomorph_injective (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) conjDiffeomorph x) :=
  (conjDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The mirror image of the tube `hopfTube 0` under the conjugation of the second complex
coordinate: a tube of the complex Hopf link with its second circle reversed. -/
def hopfTubeMirror : Knot.Tube (complexHopf.reorient ![false, true]) :=
  ((hopfTube 0).map conjDiffeomorph conjDiffeomorph.contMDiff conjDiffeomorph.injective
    mfderiv_conjDiffeomorph_injective).copy _ (Fin.forall_fin_two.2
      ⟨fun t => (conjDiffeomorph_complexHopf_zero t).symm,
        fun t => (conjDiffeomorph_complexHopf_one t).symm⟩)

/-- The first circle and its parallel with respect to the mirror image of the tube are those of
the tube `hopfTube 0`. -/
theorem corePair_hopfTubeMirror : hopfTubeMirror.corePair 0 = (hopfTube 0).corePair 0 :=
  Knot.Link.ext fun j t => conjDiffeomorph_hopfTube_zero_natCast j t

/-- The first circle and its parallel with respect to the mirror image of the tube have linking
number `0`: the tube is adapted to the framing `0`. -/
theorem sphereLinkingNumber_corePair_hopfTubeMirror :
    (hopfTubeMirror.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  rw [corePair_hopfTubeMirror, corePair_hopfTube, sphereLinkingNumber_corePair_tube]

/-- The mirror image of the band `hopfBand 0` under the conjugation of the second complex
coordinate. -/
def hopfBandMirror (p : ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  conjDiffeomorph (hopfBand 0 p)

/-- The mirror image of the band is a band between the second circle of the complex Hopf link and
the parallel of the first one. -/
theorem isBand_hopfBandMirror :
    IsBand hopfBandMirror ((complexHopf.reorient ![false, true]).component 1)
      (hopfTubeMirror.parallel 0) := by
  refine (isBand_hopfBand 0).map conjDiffeomorph.contMDiff conjDiffeomorph.injective
    mfderiv_conjDiffeomorph_injective ?_ ?_
  · rw [carrier_knot, carrier_knot]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨complexHopf 1 t, ⟨t, rfl⟩, conjDiffeomorph_complexHopf_one t⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (conjDiffeomorph_complexHopf_one t).symm⟩
  · rw [carrier_knot, carrier_knot]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩

/-- The side `x = 0` of the mirror image of the band runs along the reversed second circle. -/
theorem hopfBandMirror_zero (y : ℝ) :
    hopfBandMirror (0, y) = (complexHopf.reorient ![false, true]) 1 (π * y) := by
  unfold hopfBandMirror
  rw [hopfBand_zero, conjDiffeomorph_complexHopf_one]
  rfl

/-- The side `x = 1` of the mirror image of the band runs backwards along the parallel of the
first circle. -/
theorem hopfBandMirror_one (y : ℝ) :
    hopfBandMirror (1, y) = hopfTubeMirror 0 (0 - π * y, 1) := by
  unfold hopfBandMirror
  rw [hopfBand_one]
  rfl

/-- The mirror image of the band misses every component of the complex Hopf link other than the
second one. -/
theorem hopfBandMirror_notMem_range_of_ne (p : ℝ × ℝ) (l : Fin 2) (hl : l ≠ 1) :
    hopfBandMirror p ∉ Set.range (complexHopf l) := by
  have h0 : l = 0 := by omega
  subst h0
  rintro ⟨t, ht⟩
  rw [← conjDiffeomorph_complexHopf_zero t] at ht
  exact hopfBand_notMem_range 0 p ⟨t, conjDiffeomorph.injective ht⟩

/-- The mirror image of the band does not enter the open solid torus around the first circle. -/
theorem hopfBandMirror_notMem_openTube {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ × ℝ) 1) :
    hopfBandMirror p ∉ hopfTubeMirror 0 '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  rintro ⟨q, hq, h⟩
  exact hopfBand_notMem_openTube 0 hp ⟨q, hq, conjDiffeomorph.injective h⟩

/-- The complex Hopf link after its second circle has been slid over the first one, which carries
the framing `0`, along the mirror image of the band `hopfBand 0`. -/
def hopfSlideMirror : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  slideLink complexHopf ![false, true] hopfTubeMirror 1 0 hopfBandMirror 0 isBand_hopfBandMirror
    hopfBandMirror_zero hopfBandMirror_one fun p _ l hl => hopfBandMirror_notMem_range_of_ne p l hl

/-- The link after the slide along the mirror image of the band is the mirror image of the link
after the slide along the band. -/
theorem hopfSlideMirror_eq : hopfSlideMirror = (hopfSlide 0).mapDiffeo conjDiffeomorph := by
  refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
  · have h : hopfSlideMirror 0 = complexHopf 0 :=
      slideLink_of_ne complexHopf ![false, true] hopfTubeMirror 1 0 hopfBandMirror 0
        isBand_hopfBandMirror hopfBandMirror_zero hopfBandMirror_one
        (fun p _ l hl => hopfBandMirror_notMem_range_of_ne p l hl) (by decide)
    rw [h, Knot.Link.mapDiffeo_apply, hopfSlide_zero, conjDiffeomorph_complexHopf_zero]
  · have h1 : hopfSlideMirror 1 t = hopfBandMirror (stadiumPath t) := by
      unfold hopfSlideMirror slideLink
      rw [Knot.Link.replaceComponent_self]
      rfl
    rw [h1, Knot.Link.mapDiffeo_apply, hopfSlide_one_apply]
    rfl

/-- The slide along the mirror image of the band is undone by an isotopy as well: the link after
it is isotopic to the complex Hopf link with its second circle reversed. -/
theorem isotopic_hopfSlideMirror :
    hopfSlideMirror.IsotopicB (complexHopf.reorient ![false, true]) := by
  have h := isotopic_hopfSlide_zero.mapDiffeo conjDiffeomorph
  have e : complexHopf.mapDiffeo conjDiffeomorph = complexHopf.reorient ![false, true] :=
    Knot.Link.ext (Fin.forall_fin_two.2
      ⟨fun t => conjDiffeomorph_complexHopf_zero t, fun t => conjDiffeomorph_complexHopf_one t⟩)
  rw [hopfSlideMirror_eq, ← e]
  exact h

/-! ### The exchange of the two circles -/

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- A link of the 3-sphere is isotopic to its image under the exchange `(z, w) ↦ (w, z)` of the
two complex coordinates of `ℝ⁴ = ℂ²`: the exchange is the composite of three rotations in
coordinate planes. -/
theorem isotopic_rotate_swapPairs {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    L.IsotopicB (L.rotate Manifold.swapPairs) := by
  have h1 := L.isotopic_rotate_coordRotation (i := (0 : Fin 4)) (j := 2) (by decide) (π / 2)
  have h2 := (L.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 2 (by decide)
    (π / 2))).isotopic_rotate_coordRotation (i := (1 : Fin 4)) (j := 3) (by decide) (π / 2)
  have h3 := ((L.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 2 (by decide)
    (π / 2))).rotate (InnerProductGeometry.coordRotation (1 : Fin 4) 3 (by decide)
    (π / 2))).isotopic_rotate_coordRotation (i := (0 : Fin 4)) (j := 1) (by decide) π
  have h := (h1.trans h2).trans h3
  have e : ((L.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 2 (by decide)
      (π / 2))).rotate (InnerProductGeometry.coordRotation (1 : Fin 4) 3 (by decide)
      (π / 2))).rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) π) =
      L.rotate Manifold.swapPairs := by
    refine Knot.Link.ext fun i t => Subtype.ext ?_
    simp only [Knot.Link.coe_rotate_apply]
    rw [Manifold.swapPairs_apply]
    ext k
    fin_cases k <;>
      simp [InnerProductGeometry.coordRotation_apply]
  rwa [e] at h

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The complex Hopf link is isotopic to itself with its two circles exchanged: the exchange
`(z, w) ↦ (w, z)` of the complex coordinates is a rotation of the sphere that can be joined to the
identity. -/
theorem isotopic_reindex_swap_complexHopf :
    (complexHopf.reindex (Equiv.swap 0 1)).IsotopicB complexHopf := by
  have e : complexHopf.rotate Manifold.swapPairs = complexHopf.reindex (Equiv.swap 0 1) := by
    refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩)
    · rw [Knot.Link.coe_rotate_apply, coe_complexHopf_zero, Manifold.swapPairs_apply]
      change _ = ((complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
      rw [coe_complexHopf_one]
      simp
    · rw [Knot.Link.coe_rotate_apply, coe_complexHopf_one, Manifold.swapPairs_apply]
      change _ = ((complexHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
      rw [coe_complexHopf_zero]
      simp
  rw [← e]
  exact (isotopic_rotate_swapPairs complexHopf).symm

end Kirby

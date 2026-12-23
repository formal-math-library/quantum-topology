/-
Page coordinates on the 3-sphere minus a circle and the contact structure in them.
-/
import Canon.Knot.Legendrian
import Canon.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Page coordinates for the end links

The pair `(z, z')` of `S³ ⊆ ℂ²` with `z = √(1 - ‖w‖²) e^{it}`, `z' = w e^{-2it}` is seen in `ℝ³`
by stereographic projection from `(0, -1)`; this is `pagePoint t w`.  In these coordinates the
curves `w = const` with `‖w‖² = 1/3` are tangent to the standard contact planes of the sphere.
The deformation `contactDeform u` starts at the identity and ends in a contactomorphism onto
`ker (dz - y dx)`, so that being Legendrian becomes `w₁ w₂' - w₂ w₁' + (1 - 3‖w‖²) t' = 0`.

## Main results

* `Lasagna.EndLinkModel.coe_stereoInv_pagePoint`: the point of the sphere.
* `Lasagna.EndLinkModel.pagePoint_eq_iff`: the coordinates are injective up to periods.
* `Lasagna.EndLinkModel.deriv_pagePoint_ne_zero`: they carry immersed curves to immersed curves.
* `Lasagna.EndLinkModel.deriv_contact_pagePoint`: the contact form in these coordinates.
-/

open scoped ContDiff Real
open Set

noncomputable section

namespace Lasagna.EndLinkModel

/-- The real part of the second coordinate `w e^{-2it}`. -/
def turnRe (t : ℝ) (w : ℂ) : ℝ := w.re * Real.cos (2 * t) + w.im * Real.sin (2 * t)

/-- The imaginary part of the second coordinate `w e^{-2it}`. -/
def turnIm (t : ℝ) (w : ℂ) : ℝ := w.im * Real.cos (2 * t) - w.re * Real.sin (2 * t)

/-- The modulus of the first coordinate. -/
def pageRadius (w : ℂ) : ℝ := √(1 - (w.re ^ 2 + w.im ^ 2))

/-- The point of `ℝ³` with page coordinates `(t, w)`. -/
def pagePoint (t : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + turnRe t w)⁻¹ • !₂[pageRadius w * Real.cos t, pageRadius w * Real.sin t, turnIm t w]

/-- The turn keeps the modulus. -/
theorem turnRe_sq_add (t : ℝ) (w : ℂ) :
    turnRe t w ^ 2 + turnIm t w ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  unfold turnRe turnIm
  linear_combination (w.re ^ 2 + w.im ^ 2) * Real.sin_sq_add_cos_sq (2 * t)

/-- The squares of the coordinates on the sphere add up to one. -/
theorem radius_sq (w : ℂ) (hw : ‖w‖ < 1) :
    pageRadius w ^ 2 = 1 - (w.re ^ 2 + w.im ^ 2) ∧ 0 < pageRadius w := by
  have h : w.re ^ 2 + w.im ^ 2 < 1 := by
    have h2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    linarith
  exact ⟨Real.sq_sqrt (by linarith), Real.sqrt_pos.2 (by linarith)⟩

/-- The denominator of the projection is positive. -/
theorem one_add_turnRe_pos (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < 1 + turnRe t w := by
  have h := (radius_sq w hw).1
  have h' := (radius_sq w hw).2
  have := turnRe_sq_add t w
  nlinarith [sq_nonneg (turnIm t w), mul_pos h' h']

/-- The page coordinates depend smoothly on parameters. -/
theorem contDiff_pagePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hw : ∀ x, ‖g x‖ < 1) :
    ContDiff ℝ ∞ fun x => pagePoint (f x) (g x) := by
  have hre : ContDiff ℝ ∞ fun x => (g x).re := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ ∞ fun x => (g x).im := Complex.imCLM.contDiff.comp hg
  have hr : ContDiff ℝ ∞ fun x => pageRadius (g x) := by
    refine ContDiff.sqrt (contDiff_const.sub ((hre.pow 2).add (him.pow 2))) fun x => ?_
    exact Real.sqrt_ne_zero'.1 (radius_sq _ (hw x)).2.ne' |>.ne'
  have hc2 := Real.contDiff_cos.comp (contDiff_const.mul hf : ContDiff ℝ ∞ fun x => 2 * f x)
  have hs2 := Real.contDiff_sin.comp (contDiff_const.mul hf : ContDiff ℝ ∞ fun x => 2 * f x)
  have hc : ContDiff ℝ ∞ fun x => turnRe (f x) (g x) := (hre.mul hc2).add (him.mul hs2)
  have he : ContDiff ℝ ∞ fun x => turnIm (f x) (g x) := (him.mul hc2).sub (hre.mul hs2)
  refine ((contDiff_const.add hc).inv fun x => (one_add_turnRe_pos _ (hw x)).ne').smul ?_
  exact contDiff_euclidean.2 fun i => by
    fin_cases i
    · simpa using hr.mul (Real.contDiff_cos.comp hf)
    · simpa using hr.mul (Real.contDiff_sin.comp hf)
    · simpa using he

/-- The page coordinates have period `2π` in the angle. -/
theorem pagePoint_add_int_mul (t : ℝ) (w : ℂ) (k : ℤ) :
    pagePoint (t + k * (2 * π)) w = pagePoint t w := by
  have h : 2 * (t + k * (2 * π)) = 2 * t + ((2 * k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  have hs := Real.sin_periodic.int_mul (2 * k) (2 * t)
  have hc := Real.cos_periodic.int_mul (2 * k) (2 * t)
  simp only [pagePoint, turnRe, turnIm, h, hs, hc, Real.cos_periodic.int_mul k t,
    Real.sin_periodic.int_mul k t]

/-- **The page coordinates are injective up to periods.** -/
theorem pagePoint_eq_iff {t t' : ℝ} {w w' : ℂ} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    pagePoint t w = pagePoint t' w' ↔ (∃ k : ℤ, t = t' + k * (2 * π)) ∧ w = w' := by
  constructor
  swap
  · rintro ⟨⟨k, rfl⟩, rfl⟩
    exact pagePoint_add_int_mul _ _ _
  intro h
  have hd := one_add_turnRe_pos t hw
  have hd' := one_add_turnRe_pos t' hw'
  obtain ⟨hr, hr0⟩ := radius_sq w hw
  obtain ⟨hr', hr0'⟩ := radius_sq w' hw'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [pagePoint] at h0 h1 h2
  field_simp at h0 h1 h2
  -- the sum of the squares of the three coordinates gives the denominator
  have hS := turnRe_sq_add t w
  have hS' := turnRe_sq_add t' w'
  have hcs := Real.sin_sq_add_cos_sq t
  have hcs' := Real.sin_sq_add_cos_sq t'
  have e0 := congrArg (· ^ 2) h0
  have e1 := congrArg (· ^ 2) h1
  have e2 := congrArg (· ^ 2) h2
  have hsum : ((1 - turnRe t w) * (1 + turnRe t' w') - (1 - turnRe t' w') * (1 + turnRe t w))
      * ((1 + turnRe t w) * (1 + turnRe t' w')) = 0 := by
    linear_combination e0 + e1 + e2 - (1 + turnRe t' w') ^ 2 * (pageRadius w ^ 2 * hcs + hr + hS) +
      (1 + turnRe t w) ^ 2 * (pageRadius w' ^ 2 * hcs' + hr' + hS')
  have hc : turnRe t w = turnRe t' w' := by
    have := (mul_eq_zero.1 hsum).resolve_right (mul_pos hd hd').ne'
    linarith
  rw [hc] at h0 h1 h2
  have a0 : pageRadius w * Real.cos t = pageRadius w' * Real.cos t' :=
    mul_right_cancel₀ hd'.ne' (by linarith)
  have a1 : pageRadius w * Real.sin t = pageRadius w' * Real.sin t' :=
    mul_right_cancel₀ hd'.ne' (by linarith)
  have a2 : turnIm t w = turnIm t' w' := mul_right_cancel₀ hd'.ne' (by linarith)
  have hR : pageRadius w = pageRadius w' := by
    refine (sq_eq_sq₀ hr0.le hr0'.le).1 ?_
    linear_combination (pageRadius w * Real.cos t + pageRadius w' * Real.cos t') * a0 +
      (pageRadius w * Real.sin t + pageRadius w' * Real.sin t') * a1 - pageRadius w ^ 2 * hcs +
      pageRadius w' ^ 2 * hcs'
  rw [← hR] at a0 a1
  have hang : (t : Real.Angle) = t' :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ hr0.ne' a0) (mul_left_cancel₀ hr0.ne' a1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  refine ⟨⟨k, by linarith⟩, ?_⟩
  have ht : t = t' + k * (2 * π) := by linarith
  have hct : Real.cos (2 * t') = Real.cos (2 * t) := by
    rw [ht, show 2 * (t' + k * (2 * π)) = 2 * t' + ((2 * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_periodic.int_mul (2 * k)]
  have hst : Real.sin (2 * t') = Real.sin (2 * t) := by
    rw [ht, show 2 * (t' + k * (2 * π)) = 2 * t' + ((2 * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.sin_periodic.int_mul (2 * k)]
  unfold turnRe at hc
  unfold turnIm at a2
  rw [hct, hst] at hc a2
  have hu := Real.sin_sq_add_cos_sq (2 * t)
  apply Complex.ext
  · linear_combination Real.cos (2 * t) * hc - Real.sin (2 * t) * a2 - (w.re - w'.re) * hu
  · linear_combination Real.sin (2 * t) * hc + Real.cos (2 * t) * a2 - (w.im - w'.im) * hu

/-- A curve of page coordinates that is immersed gives an immersed curve of `ℝ³`. -/
theorem deriv_pagePoint_ne_zero {τ a b : ℝ → ℝ} {τ' a' b' θ : ℝ} (hτ : HasDerivAt τ τ' θ)
    (ha : HasDerivAt a a' θ) (hb : HasDerivAt b b' θ) (hw : ∀ s, ‖(⟨a s, b s⟩ : ℂ)‖ < 1)
    (h : τ' ≠ 0 ∨ a' ≠ 0 ∨ b' ≠ 0) :
    deriv (fun s => pagePoint (τ s) ⟨a s, b s⟩) θ ≠ 0 := by
  intro hzero
  set R : ℝ → ℝ := fun s => pageRadius ⟨a s, b s⟩
  obtain ⟨hR2, hR0⟩ := radius_sq _ (hw θ)
  have hR : HasDerivAt R (-(2 * a θ * a' + 2 * b θ * b') / (2 * R θ)) θ := by
    have h1 : HasDerivAt (fun s => 1 - (a s ^ 2 + b s ^ 2)) (-(2 * a θ * a' + 2 * b θ * b')) θ := by
      simpa using ((ha.fun_pow 2).fun_add (hb.fun_pow 2)).const_sub 1
    exact h1.sqrt (Real.sqrt_ne_zero'.1 hR0.ne').ne'
  set Rd := -(2 * a θ * a' + 2 * b θ * b') / (2 * R θ)
  have h2τ : HasDerivAt (fun s => 2 * τ s) (2 * τ') θ := hτ.const_mul 2
  set C := Real.cos (2 * τ θ) with hC
  set S := Real.sin (2 * τ θ) with hS
  have hc : HasDerivAt (fun s => 1 + turnRe (τ s) ⟨a s, b s⟩)
      (a' * C + a θ * (-S * (2 * τ')) + (b' * S + b θ * (C * (2 * τ')))) θ :=
    ((ha.fun_mul h2τ.cos).fun_add (hb.fun_mul h2τ.sin)).const_add 1
  have he : HasDerivAt (fun s => turnIm (τ s) ⟨a s, b s⟩)
      (b' * C + b θ * (-S * (2 * τ')) - (a' * S + a θ * (C * (2 * τ')))) θ :=
    (hb.fun_mul h2τ.cos).fun_sub (ha.fun_mul h2τ.sin)
  set cd := a' * C + a θ * (-S * (2 * τ')) + (b' * S + b θ * (C * (2 * τ'))) with hcd
  set ed := b' * C + b θ * (-S * (2 * τ')) - (a' * S + a θ * (C * (2 * τ'))) with hed
  set d := 1 + turnRe (τ θ) ⟨a θ, b θ⟩ with hd'
  have hd : 0 < d := one_add_turnRe_pos _ (hw θ)
  -- each coordinate of the derivative vanishes
  have hcoord : ∀ (j : Fin 3) {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' θ →
      (∀ s, pagePoint (τ s) ⟨a s, b s⟩ j = (1 + turnRe (τ s) ⟨a s, b s⟩)⁻¹ * f s) →
      f' * d = f θ * cd := by
    intro j f f' hf hj
    have hx := (hc.fun_inv hd.ne').fun_mul hf
    rw [funext fun s => (hj s).symm] at hx
    have hP : DifferentiableAt ℝ (fun s => pagePoint (τ s) ⟨a s, b s⟩) θ := by
      unfold pagePoint
      refine (hc.differentiableAt.inv hd.ne').smul (differentiableAt_euclidean.2 fun i => ?_)
      fin_cases i
      · simpa using hR.differentiableAt.fun_mul hτ.cos.differentiableAt
      · simpa using hR.differentiableAt.fun_mul hτ.sin.differentiableAt
      · simpa using he.differentiableAt
    have hx' := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt θ hP.hasDerivAt
    rw [hzero, map_zero] at hx'
    have := hx.unique hx'
    field_simp at this
    rcases div_eq_zero_iff.1 this with h' | h'
    · linear_combination h'
    · exact absurd h' (pow_ne_zero 2 hd.ne')
  have h0 := hcoord 0 (hR.fun_mul hτ.cos) fun s => by simp [pagePoint, R]
  have h1 := hcoord 1 (hR.fun_mul hτ.sin) fun s => by simp [pagePoint, R]
  have h2 := hcoord 2 he fun s => by simp [pagePoint]
  have hu := Real.sin_sq_add_cos_sq (τ θ)
  have hτ0 : τ' = 0 := by
    have : R θ ^ 2 * τ' * d = 0 := by
      linear_combination (R θ * Real.cos (τ θ)) * h1 - (R θ * Real.sin (τ θ)) * h0 -
        R θ ^ 2 * τ' * d * hu
    rcases mul_eq_zero.1 this with h' | h'
    · exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hR0.ne')
    · exact absurd h' hd.ne'
  have hRd : Rd * d = R θ * cd := by
    linear_combination Real.cos (τ θ) * h0 + Real.sin (τ θ) * h1 + (R θ * cd - Rd * d) * hu
  -- differentiate the equation of the sphere
  set e := turnIm (τ θ) ⟨a θ, b θ⟩ with he'
  have hsph : R θ * Rd + (d - 1) * cd + e * ed = 0 := by
    have hu2 := Real.sin_sq_add_cos_sq (2 * τ θ)
    have hRR : R θ * Rd = -(a θ * a' + b θ * b') := by
      have hR0' : R θ ≠ 0 := hR0.ne'
      simp only [Rd]
      field_simp
    simp only [hd', he', hcd, hed, turnRe, turnIm, ← hC, ← hS] at hu2 ⊢
    linear_combination hRR + (a θ * a' + b θ * b') * hu2
  have hcd0 : cd = 0 := by
    refine (mul_eq_zero.1 (?_ : d * cd = 0)).resolve_left hd.ne'
    have hsum : R θ ^ 2 + (d - 1) ^ 2 + e ^ 2 = 1 := by
      simp only [hd', he']
      linear_combination hR2 + turnRe_sq_add (τ θ) ⟨a θ, b θ⟩
    linear_combination d * hsph - R θ * hRd - e * h2 - cd * hsum
  have hed0 : ed = 0 := by
    rw [hcd0, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right hd.ne'
  rw [hτ0] at hcd hed h
  rcases h with h | h | h
  · exact h rfl
  · refine h ?_
    linear_combination C * hcd0 - S * hed0 - C * hcd + S * hed -
      a' * Real.sin_sq_add_cos_sq (2 * τ θ)
  · refine h ?_
    linear_combination S * hcd0 + C * hed0 - S * hcd - C * hed -
      b' * Real.sin_sq_add_cos_sq (2 * τ θ)

/-- The point of the sphere with page coordinates `(t, w)`, written in `ℝ⁴`. -/
theorem coe_stereoInv_pagePoint (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    (Knot.stereoInv (pagePoint t w) : EuclideanSpace ℝ (Fin 4)) =
      !₂[pageRadius w * Real.cos t, pageRadius w * Real.sin t, turnIm t w, -turnRe t w] := by
  set c := turnRe t w with hc
  set e := turnIm t w with he
  set R := pageRadius w with hR
  have hd : 0 < 1 + c := one_add_turnRe_pos t hw
  have hsum : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 + e ^ 2 + (-c) ^ 2 = 1 := by
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t + (radius_sq w hw).1 + turnRe_sq_add t w
  have hv : Knot.stereoVec (pagePoint t w) = (2 * (1 + c)⁻¹) •
      (!₂[R * Real.cos t, R * Real.sin t, e, -c] : EuclideanSpace ℝ (Fin 4)) := by
    have hn : ‖pagePoint t w‖ ^ 2 - 1 = -(2 * (1 + c)⁻¹ * c) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      simp [pagePoint, ← hc, ← he, ← hR]
      field_simp
      linear_combination hsum
    unfold Knot.stereoVec
    rw [hn]
    ext i
    fin_cases i <;> simp [pagePoint, ← hc, ← he, ← hR] <;> ring
  have hone : ‖(!₂[R * Real.cos t, R * Real.sin t, e, -c] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, one_pow]
    simpa using hsum
  have h2 : ‖2 * (1 + c)⁻¹‖ = 2 * (1 + c)⁻¹ := Real.norm_of_nonneg (by positivity)
  simp only [Knot.stereoInv, hv, norm_smul, hone, mul_one, h2, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-! ### Towards `ker (dz - y dx)` -/

/-- The horizontal coordinate `x` of the deformation. -/
def deformX (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 + u * p 1 * p 2) / (1 + (u * p 2) ^ 2)

/-- The second coordinate before its stretch. -/
def deformY (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 1 - u * p 0 * p 2) / (1 + (u * p 2) ^ 2)

/-- The deformation of `ℝ³` from the identity at `u = 0` to the contactomorphism at `u = 1`. -/
def contactDeform (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[deformX u p, (1 + 3 * u) * deformY u p,
    p 2 * (1 + u * (deformX u p ^ 2 + deformY u p ^ 2)) + 2 * u * (deformX u p * deformY u p)]

/-- The height recovered from a deformed point. -/
def undeformHeight (u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q 2 - 2 * u * (q 0 * (q 1 / (1 + 3 * u)))) /
    (1 + u * (q 0 ^ 2 + (q 1 / (1 + 3 * u)) ^ 2))

/-- The inverse of the deformation at a parameter `u ≥ 0`. -/
def contactUndeform (u : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 - u * (q 1 / (1 + 3 * u)) * undeformHeight u q,
    q 1 / (1 + 3 * u) + u * q 0 * undeformHeight u q, undeformHeight u q]

/-- The deformation starts at the identity. -/
theorem contactDeform_zero (p : EuclideanSpace ℝ (Fin 3)) : contactDeform 0 p = p := by
  ext i
  fin_cases i <;> simp [contactDeform, deformX, deformY]

/-- The deformation has a left inverse. -/
theorem contactUndeform_contactDeform {u : ℝ} (hu : 0 ≤ u) (p : EuclideanSpace ℝ (Fin 3)) :
    contactUndeform u (contactDeform u p) = p := by
  set D := 1 + (u * p 2) ^ 2 with hD
  have hD0 : D ≠ 0 := by positivity
  have hY : (1 + 3 * u) * deformY u p / (1 + 3 * u) = deformY u p :=
    mul_div_cancel_left₀ _ (by positivity)
  have hT : undeformHeight u (contactDeform u p) = p 2 := by
    have h : 1 + u * (deformX u p ^ 2 + deformY u p ^ 2) ≠ 0 := by positivity
    simp only [undeformHeight, contactDeform, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hY]
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ h]
  ext i
  fin_cases i
  · simp only [contactUndeform, PiLp.toLp_apply, Matrix.cons_val_zero, Fin.zero_eta, hT]
    simp only [contactDeform, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hY]
    simp only [deformX, deformY, ← hD]
    field_simp
    rw [hD]
    ring
  · simp only [contactUndeform, PiLp.toLp_apply, Matrix.cons_val_one, Fin.mk_one, hT]
    simp only [contactDeform, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hY]
    simp only [deformX, deformY, ← hD]
    field_simp
    rw [hD]
    ring
  · simpa [contactUndeform] using hT

/-- The deformation depends smoothly on parameters. -/
theorem contDiff_contactDeform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => contactDeform (f x) (g x) := by
  have hp := contDiff_euclidean.1 hg
  have hne : ∀ x, 1 + (f x * g x 2) ^ 2 ≠ 0 := fun x => by positivity
  have hden : ContDiff ℝ ∞ fun x => 1 + (f x * g x 2) ^ 2 :=
    contDiff_const.add ((hf.mul (hp 2)).pow 2)
  have hX : ContDiff ℝ ∞ fun x => deformX (f x) (g x) :=
    ((hp 0).add ((hf.mul (hp 1)).mul (hp 2))).div hden hne
  have hY : ContDiff ℝ ∞ fun x => deformY (f x) (g x) :=
    ((hp 1).sub ((hf.mul (hp 0)).mul (hp 2))).div hden hne
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [contactDeform] using hX
  · simpa [contactDeform] using (contDiff_const.add (contDiff_const.mul hf)).mul hY
  · simpa [contactDeform] using ((hp 2).mul (contDiff_const.add
      (hf.mul ((hX.pow 2).add (hY.pow 2))))).add
      ((contDiff_const.mul hf).mul (hX.mul hY))

/-- The deformation keeps immersed curves immersed. -/
theorem deriv_contactDeform_ne_zero {u : ℝ} (hu : 0 ≤ u) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ} (hγ : DifferentiableAt ℝ γ θ) (h : deriv γ θ ≠ 0) :
    deriv (fun s => contactDeform u (γ s)) θ ≠ 0 := by
  intro h0
  have hU : DifferentiableAt ℝ (contactUndeform u) (contactDeform u (γ θ)) := by
    have hh : DifferentiableAt ℝ (undeformHeight u) (contactDeform u (γ θ)) := by
      unfold undeformHeight
      have hq : ∀ j, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q j)
          (contactDeform u (γ θ)) := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
      have hY : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q 1 / (1 + 3 * u))
          (contactDeform u (γ θ)) := (hq 1).fun_mul (differentiableAt_const (1 + 3 * u)⁻¹)
      have hN := (hq 2).fun_sub (((hq 0).fun_mul hY).const_mul (2 * u))
      have hD := ((((hq 0).fun_pow 2).fun_add (hY.fun_pow 2)).const_mul u).const_add 1
      exact hN.fun_mul (hD.inv (by positivity))
    unfold contactUndeform
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hd : DifferentiableAt ℝ (fun s => contactDeform u (γ s)) θ :=
    ((contDiff_contactDeform contDiff_const contDiff_id).differentiable (by simp) _).comp θ hγ
  have h1 := hU.hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt
  rw [h0, map_zero, show contactUndeform u ∘ (fun s => contactDeform u (γ s)) = γ from
    funext fun s => contactUndeform_contactDeform hu (γ s)] at h1
  exact h h1.deriv

/-- **The contact form in page coordinates.**  Along a curve `(τ, a + ib)` the form
`dz - y dx` at the deformed point is a positive multiple of
`a b' - b a' + (1 - 3 (a² + b²)) τ'`. -/
theorem deriv_contact_pagePoint {τ a b : ℝ → ℝ} {τ' a' b' θ : ℝ} (hτ : HasDerivAt τ τ' θ)
    (ha : HasDerivAt a a' θ) (hb : HasDerivAt b b' θ) (hw : ∀ s, ‖(⟨a s, b s⟩ : ℂ)‖ < 1) :
    deriv (fun s => contactDeform 1 (pagePoint (τ s) ⟨a s, b s⟩)) θ 2 -
        contactDeform 1 (pagePoint (τ θ) ⟨a θ, b θ⟩) 1 *
          deriv (fun s => contactDeform 1 (pagePoint (τ s) ⟨a s, b s⟩)) θ 0 =
      2 / ((1 + turnRe (τ θ) ⟨a θ, b θ⟩) ^ 2 + turnIm (τ θ) ⟨a θ, b θ⟩ ^ 2) *
        (a θ * b' - b θ * a' + (1 - 3 * (a θ ^ 2 + b θ ^ 2)) * τ') := by
  -- the coordinates of the point of the sphere
  set A : ℝ → ℝ := fun s => pageRadius ⟨a s, b s⟩ * Real.cos (τ s)
  set B : ℝ → ℝ := fun s => pageRadius ⟨a s, b s⟩ * Real.sin (τ s)
  set c : ℝ → ℝ := fun s => turnRe (τ s) ⟨a s, b s⟩
  set e : ℝ → ℝ := fun s => turnIm (τ s) ⟨a s, b s⟩
  set D : ℝ → ℝ := fun s => (1 + c s) ^ 2 + e s ^ 2
  have hc1 : ∀ s, 0 < 1 + c s := fun s => one_add_turnRe_pos _ (hw s)
  have hD : ∀ s, 0 < D s := fun s => by have := hc1 s; simp only [D]; positivity
  have hsum : ∀ s, A s ^ 2 + B s ^ 2 + c s ^ 2 + e s ^ 2 = 1 := fun s => by
    simp only [A, B, c, e]
    linear_combination pageRadius ⟨a s, b s⟩ ^ 2 * Real.sin_sq_add_cos_sq (τ s) +
      (radius_sq _ (hw s)).1 + turnRe_sq_add (τ s) ⟨a s, b s⟩
  set NX : ℝ → ℝ := fun s => A s * (1 + c s) + B s * e s
  set NY : ℝ → ℝ := fun s => B s * (1 + c s) - A s * e s
  have hX : ∀ s, deformX 1 (pagePoint (τ s) ⟨a s, b s⟩) = NX s / D s := fun s => by
    have := (hc1 s).ne'
    have := (hD s).ne'
    simp only [deformX, NX, D, A, B, c, e, pagePoint] at *
    simp
    field_simp
  have hY : ∀ s, deformY 1 (pagePoint (τ s) ⟨a s, b s⟩) = NY s / D s := fun s => by
    have := (hc1 s).ne'
    have := (hD s).ne'
    simp only [deformY, NY, D, A, B, c, e, pagePoint] at *
    simp
    field_simp
  have hT : ∀ s, contactDeform 1 (pagePoint (τ s) ⟨a s, b s⟩) 2 =
      2 * e s / D s + 2 * (NX s / D s * (NY s / D s)) := fun s => by
    have := (hc1 s).ne'
    have := (hD s).ne'
    have he2 : pagePoint (τ s) ⟨a s, b s⟩ 2 = e s / (1 + c s) := by
      simp [pagePoint, c, e, div_eq_inv_mul]
    simp only [contactDeform, hX, hY, PiLp.toLp_apply, Matrix.cons_val, mul_one, one_mul, he2]
    field_simp
    simp only [NX, NY, D]
    linear_combination e s * ((1 + c s) ^ 2 + e s ^ 2) * hsum s
  obtain ⟨hR2, hR0⟩ := radius_sq _ (hw θ)
  have hτd := hτ.differentiableAt
  have had := ha.differentiableAt
  have hbd := hb.differentiableAt
  have hR : DifferentiableAt ℝ (fun s => pageRadius ⟨a s, b s⟩) θ :=
    (((had.fun_pow 2).fun_add (hbd.fun_pow 2)).const_sub 1).sqrt
      (Real.sqrt_ne_zero'.1 hR0.ne').ne'
  have hA : HasDerivAt A (deriv A θ) θ := (hR.fun_mul hτd.cos).hasDerivAt
  have hB : HasDerivAt B (deriv B θ) θ := (hR.fun_mul hτd.sin).hasDerivAt
  have hAB : A θ * deriv B θ - B θ * deriv A θ =
      (1 - (a θ ^ 2 + b θ ^ 2)) * τ' := by
    rw [(hR.hasDerivAt.fun_mul hτ.cos).deriv, (hR.hasDerivAt.fun_mul hτ.sin).deriv]
    simp only [A, B]
    linear_combination τ' * pageRadius ⟨a θ, b θ⟩ ^ 2 * Real.sin_sq_add_cos_sq (τ θ) + τ' * hR2
  set C := Real.cos (2 * τ θ)
  set S := Real.sin (2 * τ θ)
  have h2τ : HasDerivAt (fun s => 2 * τ s) (2 * τ') θ := hτ.const_mul 2
  have hc : HasDerivAt c (a' * C + a θ * (-S * (2 * τ')) + (b' * S + b θ * (C * (2 * τ')))) θ :=
    (ha.fun_mul h2τ.cos).fun_add (hb.fun_mul h2τ.sin)
  have he : HasDerivAt e (b' * C + b θ * (-S * (2 * τ')) - (a' * S + a θ * (C * (2 * τ')))) θ :=
    (hb.fun_mul h2τ.cos).fun_sub (ha.fun_mul h2τ.sin)
  set cd := a' * C + a θ * (-S * (2 * τ')) + (b' * S + b θ * (C * (2 * τ'))) with hcd
  set ed := b' * C + b θ * (-S * (2 * τ')) - (a' * S + a θ * (C * (2 * τ'))) with hed
  have hce : c θ * ed - e θ * cd = a θ * b' - b θ * a' - 2 * (a θ ^ 2 + b θ ^ 2) * τ' := by
    simp only [c, e, turnRe, turnIm, hcd, hed, C, S]
    linear_combination (a θ * b' - b θ * a' - 2 * (a θ ^ 2 + b θ ^ 2) * τ') *
      Real.sin_sq_add_cos_sq (2 * τ θ)
  have hNX := (hA.fun_mul (hc.const_add 1)).fun_add (hB.fun_mul he)
  have hNY := (hB.fun_mul (hc.const_add 1)).fun_sub (hA.fun_mul he)
  have hDd : HasDerivAt D (2 * (1 + c θ) * cd + 2 * e θ * ed) θ := by
    simpa using ((hc.const_add 1).fun_pow 2).fun_add (he.fun_pow 2)
  have hqX := hNX.fun_div hDd (hD θ).ne'
  have hqY := hNY.fun_div hDd (hD θ).ne'
  have hqT := ((he.const_mul 2).fun_div hDd (hD θ).ne').fun_add
    ((hqX.fun_mul hqY).const_mul 2)
  have hP : DifferentiableAt ℝ (fun s => contactDeform 1 (pagePoint (τ s) ⟨a s, b s⟩)) θ := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact hqX.differentiableAt.congr_of_eventuallyEq
        (.of_forall fun s => by simp [contactDeform, hX, NX])
    · exact (hqY.differentiableAt.const_mul (1 + 3 * 1)).congr_of_eventuallyEq
        (.of_forall fun s => by simp [contactDeform, hY, NY])
    · exact hqT.differentiableAt.congr_of_eventuallyEq
        (.of_forall fun s => by simp [hT, NX, NY])
  have hd0 : deriv (fun s => contactDeform 1 (pagePoint (τ s) ⟨a s, b s⟩)) θ 0 = _ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ
      hP.hasDerivAt).unique (hqX.congr_of_eventuallyEq
        (.of_forall fun s => by simp [contactDeform, hX, NX]))
  have hd2 : deriv (fun s => contactDeform 1 (pagePoint (τ s) ⟨a s, b s⟩)) θ 2 = _ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ
      hP.hasDerivAt).unique (hqT.congr_of_eventuallyEq
        (.of_forall fun s => by simp [hT, NX, NY]))
  rw [hd0, hd2]
  simp only [contactDeform, hY, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, NY,
    D]
  have := (hD θ).ne'
  simp only [D] at this
  simp only [show turnRe (τ θ) ⟨a θ, b θ⟩ = c θ from rfl,
    show turnIm (τ θ) ⟨a θ, b θ⟩ = e θ from rfl]
  field_simp
  linear_combination
    (-2 * ((1 + c θ) ^ 2 + e θ ^ 2) * (ed * (1 + c θ) - e θ * cd)) * hsum θ +
    2 * ((1 + c θ) ^ 2 + e θ ^ 2) ^ 2 * (hAB + hce)

end Lasagna.EndLinkModel

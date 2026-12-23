/-
The standard tube maps of the great circle in the 3-sphere.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.ProductCurve
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The standard tube maps of the great circle in the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, and the great circle is `t ↦ (e^{it}, 0)`.  For an
integer `k` the map `(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)` of `ℝ × ℂ` into the sphere
parametrizes a tubular neighbourhood of the great circle: the standard one for `k = 0`, and the
one twisted `k` times around the circle in general.  Its parallel is the curve
`t ↦ (e^{it}, e^{ikt}) / √2`.

This file proves that these maps are smooth, periodic, injective modulo the period and have
injective differential.  It does not use the definition of a tube, so that these facts are
available wherever a tube of the great circle has to be built.

## Main results

* `Knot.SphereTube.tubeFun`, `Knot.SphereTube.tubeMap`: the map, into `ℝ⁴` and into the sphere.
* `Knot.SphereTube.contMDiff_tubeMap`, `Knot.SphereTube.mfderiv_tubeMap_injective`,
  `Knot.SphereTube.tubeMap_add_two_pi`, `Knot.SphereTube.tubeMap_injective`,
  `Knot.SphereTube.tubeMap_zero`: the properties that make it a tube.
* `Knot.SphereTube.greatCircle`: the great circle, as a knot in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.SphereTube

/-- The second complex coordinate `e^{ikt} w` of the `k` times twisted tube, before
normalisation. -/
def twist (k : ℤ) (p : ℝ × ℂ) : ℂ := Complex.exp ((k : ℂ) * p.1 * Complex.I) * p.2

/-- The normalising factor `√(1 + |w|²)` of the tube. -/
def rho (p : ℝ × ℂ) : ℝ := Real.sqrt (1 + ‖p.2‖ ^ 2)

/-- The `k` times twisted tube of the great circle, as a map into `ℝ⁴`:
`(t, w) ↦ (cos t, sin t, Re (e^{ikt} w), Im (e^{ikt} w)) / √(1 + |w|²)`. -/
def tubeFun (k : ℤ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (rho p)⁻¹ • !₂[Real.cos p.1, Real.sin p.1, (twist k p).re, (twist k p).im]

/-- The normalising factor is positive. -/
theorem rho_pos (p : ℝ × ℂ) : 0 < rho p := by
  unfold rho; positivity

/-- The square of the normalising factor. -/
theorem rho_sq (p : ℝ × ℂ) : rho p ^ 2 = 1 + ‖p.2‖ ^ 2 := by
  unfold rho; rw [Real.sq_sqrt]; positivity

/-- Twisting does not change the modulus of the disc coordinate. -/
theorem norm_twist (k : ℤ) (p : ℝ × ℂ) : ‖twist k p‖ = ‖p.2‖ := by
  unfold twist
  rw [norm_mul]
  have : ((k : ℂ) * (p.1 : ℂ) * Complex.I) = (((k : ℝ) * p.1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The sum of the squares of the real and imaginary parts of the twisted coordinate. -/
theorem twist_re_sq_add_im_sq (k : ℤ) (p : ℝ × ℂ) :
    (twist k p).re ^ 2 + (twist k p).im ^ 2 = ‖p.2‖ ^ 2 := by
  rw [← norm_twist k p, Complex.sq_norm, Complex.normSq_apply]; ring

/-- The tube takes its values in the unit sphere. -/
theorem norm_tubeFun (k : ℤ) (p : ℝ × ℂ) : ‖tubeFun k p‖ = 1 := by
  have h := rho_pos p
  unfold tubeFun
  rw [norm_smul, EuclideanSpace.norm_eq, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h)]
  have : ∑ i, ‖(!₂[Real.cos p.1, Real.sin p.1, (twist k p).re, (twist k p).im] :
      EuclideanSpace ℝ (Fin 4)) i‖ ^ 2 = rho p ^ 2 := by
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    simp
    rw [rho_sq, ← twist_re_sq_add_im_sq k p]
    have := Real.cos_sq_add_sin_sq p.1
    linarith
  rw [this, Real.sqrt_sq h.le, inv_mul_cancel₀ h.ne']

/-- The tube takes its values in the unit sphere. -/
theorem tubeFun_mem_sphere (k : ℤ) (p : ℝ × ℂ) :
    tubeFun k p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  simp [norm_tubeFun]

/-- The twisted coordinate is a smooth function. -/
theorem contDiff_twist (k : ℤ) : ContDiff ℝ ∞ (twist k) := by
  unfold twist
  apply ContDiff.mul
  · apply (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
    apply ContDiff.mul
    · apply ContDiff.mul contDiff_const
      exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    · exact contDiff_const
  · exact contDiff_snd

/-- The normalising factor is a smooth function. -/
theorem contDiff_rho : ContDiff ℝ ∞ rho := by
  unfold rho
  apply ContDiff.sqrt
  · apply ContDiff.add contDiff_const
    exact (contDiff_norm_sq ℝ).comp contDiff_snd
  · intro p; positivity

/-- The tube is a smooth map into `ℝ⁴`. -/
theorem contDiff_tubeFun (k : ℤ) : ContDiff ℝ ∞ (tubeFun k) := by
  unfold tubeFun
  refine ContDiff.smul (f := fun p => (rho p)⁻¹) ?_ ?_
  · exact contDiff_rho.inv (fun p => (rho_pos p).ne')
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.comp contDiff_fst
    · exact Real.contDiff_sin.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp (contDiff_twist k)
    · exact Complex.imCLM.contDiff.comp (contDiff_twist k)

/-- The twisted coordinate has period `2π` in the circle variable. -/
theorem twist_add_two_pi (k : ℤ) (t : ℝ) (w : ℂ) :
    twist k (t + 2 * Real.pi, w) = twist k (t, w) := by
  unfold twist
  simp only
  have : (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I
      = (k : ℂ) * (t : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The tube has period `2π` in the circle variable. -/
theorem tubeFun_add_two_pi (k : ℤ) (t : ℝ) (w : ℂ) :
    tubeFun k (t + 2 * Real.pi, w) = tubeFun k (t, w) := by
  unfold tubeFun
  simp only [twist_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rfl

/-- The core of the tube is the great circle `t ↦ (cos t, sin t, 0, 0)`. -/
theorem tubeFun_zero (k : ℤ) (t : ℝ) : tubeFun k (t, 0) = !₂[Real.cos t, Real.sin t, 0, 0] := by
  unfold tubeFun twist rho
  simp

/-- The first coordinate of a point of the tube. -/
theorem tubeFun_apply_zero (k : ℤ) (p : ℝ × ℂ) : tubeFun k p 0 = (rho p)⁻¹ * Real.cos p.1 := by
  simp [tubeFun]

/-- The second coordinate of a point of the tube. -/
theorem tubeFun_apply_one (k : ℤ) (p : ℝ × ℂ) : tubeFun k p 1 = (rho p)⁻¹ * Real.sin p.1 := by
  simp [tubeFun]

/-- The third coordinate of a point of the tube. -/
theorem tubeFun_apply_two (k : ℤ) (p : ℝ × ℂ) :
    tubeFun k p 2 = (rho p)⁻¹ * (twist k p).re := by
  simp [tubeFun]

/-- The fourth coordinate of a point of the tube. -/
theorem tubeFun_apply_three (k : ℤ) (p : ℝ × ℂ) :
    tubeFun k p 3 = (rho p)⁻¹ * (twist k p).im := by
  simp [tubeFun]

/-- Two points of `ℝ × ℂ` with the same image under the tube have the same disc coordinate, and
their circle coordinates differ by a multiple of `2π`. -/
theorem tubeFun_injective (k : ℤ) {p q : ℝ × ℂ} (h : tubeFun k p = tubeFun k q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * Real.pi) := by
  have h0 : (rho p)⁻¹ * Real.cos p.1 = (rho q)⁻¹ * Real.cos q.1 := by
    rw [← tubeFun_apply_zero k, ← tubeFun_apply_zero k, h]
  have h1 : (rho p)⁻¹ * Real.sin p.1 = (rho q)⁻¹ * Real.sin q.1 := by
    rw [← tubeFun_apply_one k, ← tubeFun_apply_one k, h]
  have h2 : (rho p)⁻¹ * (twist k p).re = (rho q)⁻¹ * (twist k q).re := by
    rw [← tubeFun_apply_two k, ← tubeFun_apply_two k, h]
  have h3 : (rho p)⁻¹ * (twist k p).im = (rho q)⁻¹ * (twist k q).im := by
    rw [← tubeFun_apply_three k, ← tubeFun_apply_three k, h]
  have hpi : 0 < (rho p)⁻¹ := inv_pos.2 (rho_pos p)
  have hqi : 0 < (rho q)⁻¹ := inv_pos.2 (rho_pos q)
  have hsq : ((rho p)⁻¹) ^ 2 = ((rho q)⁻¹) ^ 2 := by
    have e1 := Real.cos_sq_add_sin_sq p.1
    have e2 := Real.cos_sq_add_sin_sq q.1
    calc ((rho p)⁻¹) ^ 2
        = ((rho p)⁻¹ * Real.cos p.1) ^ 2 + ((rho p)⁻¹ * Real.sin p.1) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e1, mul_one]
      _ = ((rho q)⁻¹ * Real.cos q.1) ^ 2 + ((rho q)⁻¹ * Real.sin q.1) ^ 2 := by rw [h0, h1]
      _ = ((rho q)⁻¹) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
  have hr : (rho p)⁻¹ = (rho q)⁻¹ := (sq_eq_sq₀ hpi.le hqi.le).1 hsq
  rw [hr] at h0 h1 h2 h3
  have hc : Real.cos p.1 = Real.cos q.1 := mul_left_cancel₀ hqi.ne' h0
  have hs : Real.sin p.1 = Real.sin q.1 := mul_left_cancel₀ hqi.ne' h1
  have hre : (twist k p).re = (twist k q).re := mul_left_cancel₀ hqi.ne' h2
  have him : (twist k p).im = (twist k q).im := mul_left_cancel₀ hqi.ne' h3
  have hang : (p.1 : Real.Angle) = q.1 := Real.Angle.cos_sin_inj hc hs
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have htw : twist k p = twist k q := Complex.ext hre him
  refine ⟨?_, m, by rw [hm]; ring⟩
  unfold twist at htw
  have hexp : Complex.exp ((k : ℂ) * (p.1 : ℂ) * Complex.I)
      = Complex.exp ((k : ℂ) * (q.1 : ℂ) * Complex.I) := by
    have : (k : ℂ) * (p.1 : ℂ) * Complex.I = (k : ℂ) * (q.1 : ℂ) * Complex.I
        + ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : p.1 = q.1 + 2 * Real.pi * m := by linarith
      rw [this]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp] at htw
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) htw

/-- The first complex coordinate of a point of `ℝ⁴ = ℂ²`. -/
def zCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨y 0, y 1⟩

/-- The second complex coordinate of a point of `ℝ⁴ = ℂ²`. -/
def wCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨y 2, y 3⟩

/-- A left inverse of the tube up to the sine of the angle, on the region where the first complex
coordinate does not vanish: it sends the point `(e^{it}, e^{ikt} w) / √(1 + |w|²)` to
`(sin (t - t₀), w)`. -/
def unTube (k : ℤ) (t₀ : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ × ℂ :=
  ((y 1 * Real.cos t₀ - y 0 * Real.sin t₀) / ‖zCoord y‖,
    (zCoord y / (‖zCoord y‖ : ℂ)) ^ (-k) * (wCoord y / (‖zCoord y‖ : ℂ)))

/-- The first complex coordinate of a point of the tube. -/
theorem zCoord_tubeFun (k : ℤ) (p : ℝ × ℂ) :
    zCoord (tubeFun k p) = ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) := by
  apply Complex.ext
  · simp [zCoord, tubeFun_apply_zero, Complex.exp_ofReal_mul_I_re]
  · simp [zCoord, tubeFun_apply_one, Complex.exp_ofReal_mul_I_im]

/-- The second complex coordinate of a point of the tube. -/
theorem wCoord_tubeFun (k : ℤ) (p : ℝ × ℂ) :
    wCoord (tubeFun k p) = ((rho p)⁻¹ : ℝ) * twist k p := by
  apply Complex.ext
  · simp [wCoord, tubeFun_apply_two]
  · simp [wCoord, tubeFun_apply_three]

/-- The modulus of the first complex coordinate of a point of the tube. -/
theorem norm_zCoord_tubeFun (k : ℤ) (p : ℝ × ℂ) : ‖zCoord (tubeFun k p)‖ = (rho p)⁻¹ := by
  rw [zCoord_tubeFun, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 (rho_pos p))]

/-- The map `unTube` undoes the tube up to the sine of the angle. -/
theorem unTube_tubeFun (k : ℤ) (t₀ : ℝ) (p : ℝ × ℂ) :
    unTube k t₀ (tubeFun k p) = (Real.sin (p.1 - t₀), p.2) := by
  have hρ := rho_pos p
  have hρi : ((rho p)⁻¹ : ℝ) ≠ 0 := (inv_pos.2 hρ).ne'
  have hρc : (((rho p)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρi
  unfold unTube
  rw [norm_zCoord_tubeFun, zCoord_tubeFun, wCoord_tubeFun, tubeFun_apply_zero, tubeFun_apply_one]
  refine Prod.ext ?_ ?_
  · simp only
    rw [Real.sin_sub]
    field_simp
  · simp only
    rw [mul_div_cancel_left₀ _ hρc, mul_div_cancel_left₀ _ hρc]
    unfold twist
    rw [← mul_assoc, ← Complex.exp_int_mul, ← Complex.exp_add]
    have : ((-k : ℤ) : ℂ) * ((p.1 : ℂ) * Complex.I) + (k : ℂ) * (p.1 : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, one_mul]

/-- The coordinates of `ℝ⁴` are differentiable functions. -/
theorem differentiable_coord (i : Fin 4) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable

/-- The first complex coordinate is a differentiable function on `ℝ⁴`. -/
theorem differentiable_zCoord : Differentiable ℝ zCoord := by
  have : zCoord = fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [zCoord]
  rw [this]
  exact ((Complex.ofRealCLM.differentiable.comp (differentiable_coord 0)).add
    ((Complex.ofRealCLM.differentiable.comp (differentiable_coord 1)).mul_const _))

/-- The second complex coordinate is a differentiable function on `ℝ⁴`. -/
theorem differentiable_wCoord : Differentiable ℝ wCoord := by
  have : wCoord = fun y => ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [wCoord]
  rw [this]
  exact ((Complex.ofRealCLM.differentiable.comp (differentiable_coord 2)).add
    ((Complex.ofRealCLM.differentiable.comp (differentiable_coord 3)).mul_const _))

/-- The map `unTube` is differentiable where the first complex coordinate does not vanish. -/
theorem differentiableAt_unTube (k : ℤ) (t₀ : ℝ) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : zCoord y ≠ 0) : DifferentiableAt ℝ (unTube k t₀) y := by
  have hz : DifferentiableAt ℝ zCoord y := differentiable_zCoord y
  have hw : DifferentiableAt ℝ wCoord y := differentiable_wCoord y
  have hn : DifferentiableAt ℝ (fun y => ‖zCoord y‖) y := hz.norm ℝ hy
  have hn0 : ‖zCoord y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hnc : DifferentiableAt ℝ (fun y => ((‖zCoord y‖ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y hn
  have hnc0 : ((‖zCoord y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y 0) y :=
    differentiable_coord 0 y
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y 1) y :=
    differentiable_coord 1 y
  unfold unTube
  refine DifferentiableAt.prodMk ?_ ?_
  · simp only [div_eq_mul_inv]
    exact ((h1.mul_const _).sub (h0.mul_const _)).mul (hn.inv hn0)
  · simp only [div_eq_mul_inv]
    refine DifferentiableAt.mul ?_ ?_
    · have h3 : DifferentiableAt ℝ (fun y => zCoord y * ((‖zCoord y‖ : ℝ) : ℂ)⁻¹) y :=
        hz.mul (hnc.inv hnc0)
      have h4 : DifferentiableAt ℝ (fun x : ℂ => x ^ (-k))
          (zCoord y * ((‖zCoord y‖ : ℝ) : ℂ)⁻¹) :=
        (differentiableAt_zpow.2 (Or.inl (mul_ne_zero hy (inv_ne_zero hnc0)))).restrictScalars ℝ
      exact h4.comp y h3
    · exact hw.mul (hnc.inv hnc0)

/-- The map `(t, w) ↦ (sin (t - t₀), w)` has the identity as its differential at `(t₀, w₀)`. -/
theorem hasFDerivAt_sin_sub (p : ℝ × ℂ) :
    HasFDerivAt (fun q : ℝ × ℂ => (Real.sin (q.1 - p.1), q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => q.1 - p.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    hasFDerivAt_fst.sub_const _
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => Real.sin (q.1 - p.1))
      (Real.cos (p.1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := h1.sin
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => (Real.sin (q.1 - p.1), q.2))
      ((Real.cos (p.1 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    h2.prodMk hasFDerivAt_snd
  convert h3 using 1
  ext v <;> simp

/-- The differential of the tube, as a map into `ℝ⁴`, is injective at every point. -/
theorem fderiv_tubeFun_injective (k : ℤ) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (tubeFun k) p) := by
  have hF : DifferentiableAt ℝ (tubeFun k) p :=
    ((contDiff_tubeFun k).differentiable (by simp)) p
  have hz : zCoord (tubeFun k p) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_zCoord_tubeFun]
    exact (inv_pos.2 (rho_pos p)).ne'
  have hΦ : DifferentiableAt ℝ (unTube k p.1) (tubeFun k p) := differentiableAt_unTube k p.1 hz
  have hcomp : (unTube k p.1) ∘ (tubeFun k) = fun q : ℝ × ℂ => (Real.sin (q.1 - p.1), q.2) := by
    funext q; exact unTube_tubeFun k p.1 q
  have hchain : fderiv ℝ ((unTube k p.1) ∘ (tubeFun k)) p
      = (fderiv ℝ (unTube k p.1) (tubeFun k p)).comp (fderiv ℝ (tubeFun k) p) :=
    fderiv_comp p hΦ hF
  rw [hcomp, (hasFDerivAt_sin_sub p).fderiv] at hchain
  intro v₁ v₂ h
  have := congrArg (fun φ : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) => φ v₁ - φ v₂) hchain
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, h, sub_self] at this
  exact sub_eq_zero.1 this

/-- A smooth map of `ℝ × ℂ` into `ℝ⁴` with values in the unit sphere is smooth as a map into the
sphere. -/
theorem contMDiff_codRestrict {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} (hF : ContDiff ℝ ∞ F)
    (h : ∀ p, F p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (Set.codRestrict F (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiff
  exact h1.codRestrict_sphere h

/-- If the differential of a smooth map of `ℝ × ℂ` into `ℝ⁴` with values in the unit sphere is
injective at a point, so is the differential of the map into the sphere. -/
theorem mfderiv_codRestrict_injective {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ F) (h : ∀ p, F p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (p : ℝ × ℂ)
    (hinj : Function.Injective (fderiv ℝ F p)) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (Set.codRestrict F (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h) p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set G := Set.codRestrict F (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h with hG
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ G := contMDiff_codRestrict hF h
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) G p :=
    (hGs.mdifferentiable (by simp)) p
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) (G p)
  have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ G) p
      = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) G p) :=
    mfderiv_comp p hcoe hGd
  have hFG : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ G
      = F := by
    funext q; rfl
  have hmf : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F p
      = fderiv ℝ F p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  rw [hFG, hmf] at hcomp
  have key : ∀ v : ℝ × ℂ, fderiv ℝ F p v
      = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (G p))
        ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) G p) v) := fun v =>
    DFunLike.congr_fun hcomp v
  intro v₁ v₂ hv
  apply hinj
  rw [key v₁, key v₂, hv]

/-- The `k` times twisted tube of the great circle, as a map into the 3-sphere. -/
def tubeMap (k : ℤ) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict (tubeFun k) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (tubeFun_mem_sphere k)

/-- The point of `ℝ⁴` underlying a point of the tube. -/
theorem coe_tubeMap (k : ℤ) (p : ℝ × ℂ) :
    ((tubeMap k p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      = tubeFun k p := rfl

/-- The tube is a smooth map into the 3-sphere. -/
theorem contMDiff_tubeMap (k : ℤ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tubeMap k) :=
  contMDiff_codRestrict (contDiff_tubeFun k) (tubeFun_mem_sphere k)

/-- The differential of the tube, as a map into the 3-sphere, is injective at every point. -/
theorem mfderiv_tubeMap_injective (k : ℤ) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap k) p) :=
  mfderiv_codRestrict_injective (contDiff_tubeFun k) (tubeFun_mem_sphere k) p
    (fderiv_tubeFun_injective k p)

/-- The tube has period `2π` in the circle variable. -/
theorem tubeMap_add_two_pi (k : ℤ) (t : ℝ) (w : ℂ) :
    tubeMap k (t + 2 * Real.pi, w) = tubeMap k (t, w) :=
  Subtype.ext (tubeFun_add_two_pi k t w)

/-- Two points of `ℝ × ℂ` with the same image under the tube have the same disc coordinate, and
their circle coordinates differ by a multiple of `2π`. -/
theorem tubeMap_injective (k : ℤ) {p q : ℝ × ℂ} (h : tubeMap k p = tubeMap k q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * Real.pi) :=
  tubeFun_injective k (congrArg Subtype.val h)

/-- The core of the tube does not depend on the number of twists. -/
theorem tubeMap_zero (k : ℤ) (t : ℝ) : tubeMap k (t, 0) = tubeMap 0 (t, 0) := by
  apply Subtype.ext
  rw [coe_tubeMap, coe_tubeMap, tubeFun_zero, tubeFun_zero]

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, as a knot. -/
def greatCircle : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ t := tubeMap 0 (t, 0)
  contMDiff' _ := Tube.contMDiff_comp_curve (contMDiff_tubeMap 0) contDiff_id contDiff_const
  periodic' _ t := tubeMap_add_two_pi 0 t 0
  mfderiv_ne_zero' _ t :=
    Tube.mfderiv_comp_ne_zero (contMDiff_tubeMap 0) (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_tubeMap_injective 0 _)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (tubeMap_injective 0 h).2⟩

/-- The point of `ℝ⁴` at the parameter `t` of the great circle. -/
theorem coe_greatCircle (i : Fin 1) (t : ℝ) :
    ((greatCircle i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      = !₂[Real.cos t, Real.sin t, 0, 0] := by
  change tubeFun 0 (t, 0) = _
  exact tubeFun_zero 0 t

end Knot.SphereTube

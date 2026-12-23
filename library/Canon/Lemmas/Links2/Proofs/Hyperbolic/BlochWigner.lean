/-
The Bloch-Wigner function: the one of the proofs and the official one.
-/
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.RealDilogarithm
import Canon.Lemmas.StateIntegral.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume
import Canon.Published2.IdealTetrahedron.AngleVolume
import Canon.Published2.IdealTetrahedron.BlochWigner
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Triangle

/-!
# The Bloch–Wigner function

`Canon.blochWigner z` is a sum of three values of the Lobachevsky function, at angles that the
arguments of `z` and `1 - z` determine; `Canon.triangleValue` is the sum for given arguments.  The
official `Published2.IdealTetrahedron.blochWigner` is `Im Li₂(z) + arg (1 - z) log |z|`, and
`Published2.IdealTetrahedron.angleVolume z` is the sum of the Lobachevsky function over the angles
of the triangle with the vertices `0`, `1` and `z`.

## Main results

* `Published2.Links.BlochWigner.blochWigner_eq`: the two Bloch–Wigner functions are the same.
* `Published2.Links.BlochWigner.triangleValue_eq`: the sum for given arguments is the volume by the
  angles, with the sign of the orientation of the triangle.
-/

open Complex
open scoped ComplexConjugate Real EuclideanGeometry

namespace Published2.Links.BlochWigner

/-- The Lobachevsky functions are the same. -/
private theorem lobachevsky_eq : Canon.lobachevsky = Hyperbolic.lobachevsky := rfl

/-- On the upper half of the unit circle the function is twice the Lobachevsky function at half the
angle. -/
private theorem blochWigner_exp_of_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    Canon.blochWigner (exp (θ * I)) = 2 * Canon.lobachevsky (θ / 2) := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith) (by linarith)
  have he : 1 - exp (θ * I) = (2 * Real.sin (θ / 2) : ℝ) * exp ((θ / 2 - π / 2 : ℝ) * I) := by
    have hθ : θ = 2 * (θ / 2) := by ring
    apply Complex.ext
    · rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two, sub_re, one_re,
        exp_ofReal_mul_I_re, hθ, Real.cos_two_mul, Real.cos_sq']
      ring_nf
    · rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, sub_im, one_im,
        exp_ofReal_mul_I_im, hθ, Real.sin_two_mul]
      ring_nf
  have hn : ‖1 - exp (θ * I)‖ = 2 * Real.sin (θ / 2) := by
    rw [he, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [Canon.blochWigner_eq_triangleValue (exp_ne_zero _) (fun h => by simp [h] at hn; linarith)
    (a := θ) (b := θ / 2 - π / 2) (by rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul])
    (by rw [hn, ← he]), Canon.triangleValue]
  have h := Canon.lobachevsky_two_mul (θ / 2)
  have h2 := Canon.lobachevsky_add_pi (θ / 2 - π / 2)
  rw [show θ / 2 - π / 2 + π = θ / 2 + π / 2 by ring] at h2
  rw [show 2 * (θ / 2) = θ by ring] at h
  rw [show θ / 2 - π / 2 - θ = -(θ / 2 + π / 2) by ring, Canon.lobachevsky_neg, h, h2]
  ring

/-- On a ray from `0` that is not on the real line, the two functions differ by a constant. -/
private theorem sub_eq_sub {θ : ℝ} (hθ : Real.sin θ ≠ 0) (s : ℝ) :
    Complex.blochWigner (exp (s + θ * I)) - Canon.blochWigner (exp (s + θ * I)) =
      Complex.blochWigner (exp (θ * I)) - Canon.blochWigner (exp (θ * I)) := by
  set w : ℝ → ℂ := fun s => exp (s + θ * I)
  have hwim : ∀ s, (w s).im ≠ 0 := fun s => by
    simp only [w, exp_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    exact mul_ne_zero (Real.exp_pos _).ne' hθ
  have hw1 : ∀ s, 1 - w s ∈ slitPlane := fun s =>
    mem_slitPlane_iff.2 (.inr (by simpa using hwim s))
  have hnorm : ∀ s, ‖w s‖ = Real.exp s := fun s => by simp [w, norm_exp]
  have hpol : ∀ s, w s = ‖w s‖ * exp (θ * I) := fun s => by
    rw [hnorm, ofReal_exp, ← exp_add]
  have hpol' : ∀ s, 1 - w s = ‖1 - w s‖ * exp ((1 - w s).arg * I) := fun s =>
    (norm_mul_exp_arg_mul_I _).symm
  have hG : ∀ s, Canon.blochWigner (w s) = Canon.triangleValue θ (1 - w s).arg := fun s =>
    Canon.blochWigner_eq_triangleValue (exp_ne_zero _)
      (fun h => hwim s (by rw [h, one_im])) (hpol s) (hpol' s)
  have hD : ∀ s, HasDerivAt (fun s => Complex.blochWigner (w s) - Canon.blochWigner (w s)) 0 s := by
    intro s
    have hwd : HasDerivAt (fun x : ℂ => exp (x + θ * I)) (w s) s := by
      simpa [w] using ((hasDerivAt_id (s : ℂ)).add_const (θ * I)).cexp
    have him {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' s) :
        HasDerivAt (fun s => (f s).im) f'.im s := imCLM.hasFDerivAt.comp_hasDerivAt s h
    have h1 : HasDerivAt (fun s => (dilog (w s)).im) (-(1 - w s).arg) s := by
      have h := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) (hw1 s)).comp (s : ℂ) hwd
      have h := him h.comp_ofReal
      rwa [div_mul_cancel₀ _ (exp_ne_zero _), neg_im, log_im] at h
    obtain ⟨A, hA⟩ : ∃ A, HasDerivAt (fun s => (1 - w s).arg) A s := by
      have h := him ((hwd.const_sub 1).clog (hw1 s)).comp_ofReal
      simp only [log_im] at h
      exact ⟨_, h⟩
    have h2 := Canon.hasDerivAt_triangleValue (hwim s) (hasDerivAt_const s θ) hA (hpol s) (hpol' s)
    have h3 : ∀ s, Real.log ‖w s‖ = s := fun s => by rw [hnorm, Real.log_exp]
    refine ((h1.add (hA.mul (hasDerivAt_id s))).sub h2).congr_of_eventuallyEq
      (.of_forall fun s => ?_) |>.congr_deriv ?_
    · simp only [hG, Complex.blochWigner, h3]
      rfl
    · rw [h3]
      simp
      ring
  have h := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) s 0
  simpa [w] using h

/-- **The Bloch–Wigner functions agree**, for all complex numbers. -/
theorem blochWigner_eq (z : ℂ) :
    Canon.blochWigner z = Published2.IdealTetrahedron.blochWigner z := by
  show _ = Complex.blochWigner z
  by_cases h : z.im = 0
  · rw [Canon.IdealTetrahedron.blochWigner_eq_zero h, show z = z.re from Complex.ext rfl h,
      FurtherTheory.QuadType.blochWigner_ofReal]
  have h0 : z ≠ 0 := fun e => h (by rw [e, zero_im])
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hsin : Real.sin z.arg ≠ 0 := by
    rw [sin_arg]
    exact div_ne_zero h hpos.ne'
  have hray := sub_eq_sub hsin (Real.log ‖z‖)
  rw [exp_add, ← ofReal_exp, Real.exp_log hpos, norm_mul_exp_arg_mul_I] at hray
  have hcirc : ∀ θ : ℝ, Complex.blochWigner (exp (θ * I)) = 2 * Hyperbolic.lobachevsky (θ / 2) :=
    fun θ => by
      rw [Complex.blochWigner, norm_exp_ofReal_mul_I, Real.log_one, mul_zero, add_zero,
        dilog_exp_mul_I_im]
  have hC : Canon.blochWigner (exp (z.arg * I)) = 2 * Canon.lobachevsky (z.arg / 2) := by
    rcases lt_trichotomy z.arg 0 with h1 | h1 | h1
    · have h2 := blochWigner_exp_of_pos (neg_pos.2 h1) (neg_lt.1 (neg_pi_lt_arg z))
      rw [show exp (((-z.arg : ℝ) : ℂ) * I) = conj (exp (z.arg * I)) by rw [← exp_conj]; simp,
        Canon.IdealTetrahedron.blochWigner_conj, neg_div, Canon.lobachevsky_neg] at h2
      linarith
    · exact absurd (by rw [h1, Real.sin_zero]) hsin
    · exact blochWigner_exp_of_pos h1
        ((arg_le_pi z).lt_of_ne fun e => hsin (by rw [e, Real.sin_pi]))
  rw [hcirc, hC, lobachevsky_eq] at hray
  linarith

/-- The volume by the angles, through the arguments of `z` and of `1 - z`. -/
private theorem angleVolume_eq {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    Published2.IdealTetrahedron.angleVolume z = Canon.lobachevsky |z.arg| +
      Canon.lobachevsky |(1 - z).arg| + Canon.lobachevsky (π - |z.arg| - |(1 - z).arg|) := by
  have e0 : ∠ (1 : ℂ) 0 z = |z.arg| := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, angle_one_left h0]
  have e1 : ∠ (0 : ℂ) 1 z = |(1 - z).arg| := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← InnerProductGeometry.angle_neg_neg,
      neg_sub, neg_sub, sub_zero, angle_one_left (sub_ne_zero.2 h1.symm)]
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z (zero_ne_one' ℂ)
  rw [e0, EuclideanGeometry.angle_comm z 1 0, e1] at h
  rw [Published2.IdealTetrahedron.angleVolume, e0, e1, ← lobachevsky_eq,
    show ∠ (0 : ℂ) z 1 = π - |z.arg| - |(1 - z).arg| by linarith]

/-- The sum for the arguments of `z` and of `1 - z` is the volume of the ideal tetrahedron by its
angles, with the sign of the imaginary part of `z`. -/
theorem triangleValue_eq {z : ℂ} {a b : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) (ha : z = ‖z‖ * exp (a * I))
    (hb : 1 - z = ‖1 - z‖ * exp (b * I)) : Canon.triangleValue a b =
      SignType.sign z.im * Published2.IdealTetrahedron.angleVolume z := by
  rw [← Canon.blochWigner_eq_triangleValue h0 h1 ha hb]
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h2 := Canon.lobachevsky_add_pi (-((1 - z).arg - z.arg))
    rw [sign_neg h, angleVolume_eq h0 h1, abs_of_neg (arg_neg_iff.2 h),
      abs_of_nonneg (arg_nonneg_iff.2 (by simpa using h.le)), Canon.lobachevsky_neg,
      show π - -z.arg - (1 - z).arg = -((1 - z).arg - z.arg) + π by ring, h2, Canon.lobachevsky_neg,
      Canon.blochWigner, Canon.triangleValue, SignType.coe_neg_one]
    ring
  · rw [Canon.IdealTetrahedron.blochWigner_eq_zero h, h, sign_zero, SignType.coe_zero, zero_mul]
  · have h2 := Canon.lobachevsky_add_pi ((1 - z).arg - z.arg)
    rw [sign_pos h, angleVolume_eq h0 h1, abs_of_nonneg (arg_nonneg_iff.2 h.le),
      abs_of_neg (arg_neg_iff.2 (by simpa using h)), Canon.lobachevsky_neg,
      show π - z.arg - -(1 - z).arg = (1 - z).arg - z.arg + π by ring, h2, Canon.blochWigner,
      Canon.triangleValue, SignType.coe_one]
    ring

end Published2.Links.BlochWigner

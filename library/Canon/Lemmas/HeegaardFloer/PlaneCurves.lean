/-
Velocities of paths in a line or in the unit circle of the complex plane, and the derivative of
the identity map between the two manifold structures of a finite power of the plane.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Paths in lines and circles of the complex plane

* `HeegaardFloer.im_eq_zero_of_hasDerivAt`, `HeegaardFloer.re_eq_zero_of_hasDerivAt`: a path in
  the real axis has a real velocity, a path in the imaginary axis an imaginary one.
* `HeegaardFloer.exists_eq_mul_of_hasDerivAt_of_norm_eq_one`: the velocity at time `0` of a
  path `γ` in the unit circle is a real multiple of `i γ(0)`.
* `HeegaardFloer.mfderiv_pi_id`: the power `ℂ^d` is a manifold as a product of copies of the
  plane and as a vector space; the derivative of the identity map between the two is the
  identity.
-/

open scoped Manifold
open Complex

namespace HeegaardFloer

/-- The velocity of a path in the real axis is real. -/
theorem im_eq_zero_of_hasDerivAt {γ : ℝ → ℂ} {τ : ℂ} {t₀ : ℝ} (h : HasDerivAt γ τ t₀)
    (hγ : ∀ t, (γ t).im = 0) : τ.im = 0 := by
  have h1 : HasDerivAt (fun t => (γ t).im) τ.im t₀ := imCLM.hasFDerivAt.comp_hasDerivAt t₀ h
  have h2 : HasDerivAt (fun t => (γ t).im) 0 t₀ := by
    simp only [hγ]
    exact hasDerivAt_const t₀ 0
  exact h1.unique h2

/-- The velocity of a path in the imaginary axis is imaginary. -/
theorem re_eq_zero_of_hasDerivAt {γ : ℝ → ℂ} {τ : ℂ} {t₀ : ℝ} (h : HasDerivAt γ τ t₀)
    (hγ : ∀ t, (γ t).re = 0) : τ.re = 0 := by
  have h1 : HasDerivAt (fun t => (γ t).re) τ.re t₀ := reCLM.hasFDerivAt.comp_hasDerivAt t₀ h
  have h2 : HasDerivAt (fun t => (γ t).re) 0 t₀ := by
    simp only [hγ]
    exact hasDerivAt_const t₀ 0
  exact h1.unique h2

/-- The velocity of a path in the unit circle is a real multiple of `i` times its position. -/
theorem exists_eq_mul_of_hasDerivAt_of_norm_eq_one {γ : ℝ → ℂ} {τ : ℂ} {t₀ : ℝ}
    (h : HasDerivAt γ τ t₀) (hγ : ∀ t, ‖γ t‖ = 1) : ∃ r : ℝ, τ = r * (I * γ t₀) := by
  have hre : HasDerivAt (fun t => (γ t).re) τ.re t₀ := reCLM.hasFDerivAt.comp_hasDerivAt t₀ h
  have him : HasDerivAt (fun t => (γ t).im) τ.im t₀ := imCLM.hasFDerivAt.comp_hasDerivAt t₀ h
  have h1 : HasDerivAt (fun t => (γ t).re * (γ t).re + (γ t).im * (γ t).im)
      (τ.re * (γ t₀).re + (γ t₀).re * τ.re + (τ.im * (γ t₀).im + (γ t₀).im * τ.im)) t₀ :=
    HasDerivAt.add (HasDerivAt.mul hre hre) (HasDerivAt.mul him him)
  have hsq : ∀ t, (γ t).re * (γ t).re + (γ t).im * (γ t).im = 1 := by
    intro t
    rw [← normSq_apply, ← Complex.sq_norm, hγ t, one_pow]
  have h2 : HasDerivAt (fun t => (γ t).re * (γ t).re + (γ t).im * (γ t).im) 0 t₀ := by
    simp only [hsq]
    exact hasDerivAt_const t₀ 1
  have key := h1.unique h2
  have h0 := hsq t₀
  refine ⟨-(γ t₀).im * τ.re + (γ t₀).re * τ.im, ?_⟩
  apply Complex.ext
  · simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul, zero_sub, mul_im,
      zero_add]
    linear_combination (-τ.re) * h0 + ((γ t₀).re / 2) * key
  · simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul, zero_sub, mul_im,
      zero_add]
    linear_combination (-τ.im) * h0 + ((γ t₀).im / 2) * key

/-- The derivative of the identity map from the `d`-th power of the complex plane, as a product
of manifolds, to the same power as a vector space is the identity. -/
theorem mfderiv_pi_id (d : ℕ) (p : Fin d → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (fun p : Fin d → ℂ => p) p = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (fun p : Fin d → ℂ => p) p (ContinuousLinearMap.id ℂ (Fin d → ℂ)) := by
    refine ⟨continuousAt_id, ?_⟩
    have : writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
        (fun p : Fin d → ℂ => p) = id := rfl
    rw [this]
    exact (hasFDerivAt_id _).hasFDerivWithinAt
  exact h.mfderiv

end HeegaardFloer

/-
The Cauchy–Riemann equation of a map of the complex plane into an almost complex manifold, and
its invariance under holomorphic changes of the variable.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The Cauchy–Riemann equation under holomorphic reparametrisation

A real-linear map `L` of the complex numbers into a real vector space with an endomorphism `j` of
square `-1` is complex linear exactly when `L i = j (L 1)`.  This file proves that this equation,
for the derivative of a map `f` of the plane into a manifold, is preserved by composition with a
complex-differentiable map of the plane, and is reflected when the complex derivative of that map
does not vanish.

## Main statements

* `HeegaardFloer.map_I_mul_eq_of_map_I_eq`: if `L i = j (L 1)` then `L (i d) = j (L d)`.
* `HeegaardFloer.mfderiv_comp_apply_of_hasDerivAt`: the chain rule
  `D(f ∘ g)(w) v = Df(g w) (v g'(w))`.
* `HeegaardFloer.mfderiv_comp_I_eq`, `HeegaardFloer.mfderiv_I_eq_of_comp`: the Cauchy–Riemann
  equation for `f` at `g w` gives the one for `f ∘ g` at `w`, and conversely when `g'(w) ≠ 0`.
-/

open scoped Manifold

namespace HeegaardFloer

/-- Multiplication by a complex number preserves the equation `L i = j (L 1)` for a real-linear
map `L` of the complex numbers and an endomorphism `j` of square `-1`. -/
theorem map_I_mul_eq_of_map_I_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (L : ℂ →ₗ[ℝ] F)
    (j : F →ₗ[ℝ] F) (hj : ∀ v, j (j v) = -v) (h : L Complex.I = j (L 1)) (d : ℂ) :
    L (Complex.I * d) = j (L (1 * d)) := by
  have e1 : (1 : ℂ) * d = d.re • (1 : ℂ) + d.im • Complex.I := by
    apply Complex.ext <;> simp
  have eI : Complex.I * d = d.re • Complex.I + (-d.im) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [e1, eI, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, map_add, map_smul,
    map_smul, hj, neg_smul, smul_neg]

/-- If `L (i d) = j (L d)` for one non-zero complex number `d`, then `L i = j (L 1)`. -/
theorem map_I_eq_of_map_I_mul_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (L : ℂ →ₗ[ℝ] F)
    (j : F →ₗ[ℝ] F) (hj : ∀ v, j (j v) = -v) {d : ℂ} (hd : d ≠ 0)
    (h : L (Complex.I * d) = j (L (1 * d))) : L Complex.I = j (L 1) := by
  have key := map_I_mul_eq_of_map_I_eq (L.comp (LinearMap.mulRight ℝ d)) j hj
    (by simpa using h) d⁻¹
  simpa [mul_assoc, inv_mul_cancel₀ hd] using key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The chain rule for a map `f` of the plane into a manifold and a complex-differentiable map
`g` of the plane: `D(f ∘ g)(w) v = Df(g w) (v g'(w))`. -/
theorem mfderiv_comp_apply_of_hasDerivAt {f : ℂ → X} {g : ℂ → ℂ} {w d : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f (g w)) (hg : HasDerivAt g d w) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I (f ∘ g) w v = mfderiv 𝓘(ℝ, ℂ) I f (g w) (v * d) := by
  have hds : HasFDerivAt g
      ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ : ℂ →L[ℝ] ℂ) w :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hfd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w =
      ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ : ℂ →L[ℝ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    exact hds.fderiv
  rw [mfderiv_comp w hf hds.differentiableAt.mdifferentiableAt]
  show mfderiv 𝓘(ℝ, ℂ) I f (g w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w v) = _
  rw [hfd]
  show mfderiv 𝓘(ℝ, ℂ) I f (g w)
    (((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ : ℂ →L[ℝ] ℂ) v) = _
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]

/-- If the derivative of `f` at `g w` satisfies the Cauchy–Riemann equation for an endomorphism
`j` of square `-1`, so does the derivative of `f ∘ g` at `w`, for `g` complex-differentiable
at `w`. -/
theorem mfderiv_comp_I_eq {f : ℂ → X} {g : ℂ → ℂ} {w d : ℂ}
    {j : TangentSpace I (f (g w)) →L[ℝ] TangentSpace I (f (g w))} (hj : ∀ v, j (j v) = -v)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f (g w)) (hg : HasDerivAt g d w)
    (h : mfderiv 𝓘(ℝ, ℂ) I f (g w) Complex.I = j (mfderiv 𝓘(ℝ, ℂ) I f (g w) (1 : ℂ))) :
    mfderiv 𝓘(ℝ, ℂ) I (f ∘ g) w Complex.I = j (mfderiv 𝓘(ℝ, ℂ) I (f ∘ g) w (1 : ℂ)) := by
  rw [mfderiv_comp_apply_of_hasDerivAt hf hg, mfderiv_comp_apply_of_hasDerivAt hf hg]
  exact map_I_mul_eq_of_map_I_eq (F := TangentSpace I (f (g w)))
    (mfderiv 𝓘(ℝ, ℂ) I f (g w)).toLinearMap j.toLinearMap hj h d

/-- If the derivative of `f ∘ g` at `w` satisfies the Cauchy–Riemann equation for an endomorphism
`j` of square `-1`, and the complex derivative of `g` at `w` does not vanish, then the
derivative of `f` at `g w` satisfies the equation. -/
theorem mfderiv_I_eq_of_comp {f : ℂ → X} {g : ℂ → ℂ} {w d : ℂ}
    {j : TangentSpace I (f (g w)) →L[ℝ] TangentSpace I (f (g w))} (hj : ∀ v, j (j v) = -v)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f (g w)) (hg : HasDerivAt g d w) (hd : d ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℂ) I (f ∘ g) w Complex.I = j (mfderiv 𝓘(ℝ, ℂ) I (f ∘ g) w (1 : ℂ))) :
    mfderiv 𝓘(ℝ, ℂ) I f (g w) Complex.I = j (mfderiv 𝓘(ℝ, ℂ) I f (g w) (1 : ℂ)) := by
  rw [mfderiv_comp_apply_of_hasDerivAt hf hg, mfderiv_comp_apply_of_hasDerivAt hf hg] at h
  exact map_I_eq_of_map_I_mul_eq (F := TangentSpace I (f (g w)))
    (mfderiv 𝓘(ℝ, ℂ) I f (g w)).toLinearMap j.toLinearMap hj hd h

end HeegaardFloer

/-
Surjectivity of the differential of a real function of one real variable.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The differential of a real function as a map of manifolds

For a real function `f` of one real variable with derivative `f'` at `x`, regarded as a map
between the manifold `ℝ` and itself, the differential of `f` at `x` is surjective exactly when
`f' ≠ 0`.  The function `x ↦ x ^ 3 - x ^ 2` has derivative `3 x ^ 2 - 2 x`, which vanishes at `0`
and at `2 / 3` and equals `1` at `1`; the function itself vanishes exactly at `0` and at `1`.
-/

open scoped Manifold

/-- A real function with derivative `f'` at `x` is differentiable at `x` as a map of manifolds,
and its differential at `x` is surjective exactly when `f' ≠ 0`. -/
theorem HasDerivAt.mdifferentiableAt_and_surjective_mfderiv_iff {f : ℝ → ℝ} {f' x : ℝ}
    (h : HasDerivAt f f' x) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x ∧
        Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x) ↔ f' ≠ 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x :=
    mdifferentiableAt_iff_differentiableAt.2 h.differentiableAt
  have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = ContinuousLinearMap.toSpanSingleton ℝ f' := by
    rw [mfderiv_eq_fderiv]
    exact h.hasFDerivAt.fderiv
  have key : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x) ↔
      Function.Surjective fun t : ℝ => t * f' := by
    rw [hm]
    rfl
  rw [key]
  constructor
  · rintro ⟨-, hs⟩ rfl
    obtain ⟨t, ht⟩ := hs 1
    simp at ht
  · intro hf'
    exact ⟨hd, fun t => ⟨t / f', div_mul_cancel₀ t hf'⟩⟩

/-- The derivative of the function `x ↦ x ^ 3 - x ^ 2` at `x` is `3 x ^ 2 - 2 x`. -/
theorem Real.hasDerivAt_cube_sub_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 - x ^ 2) (3 * x ^ 2 - 2 * x) x := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact HasDerivAt.fun_sub h3 h2

/-- The function `x ↦ x ^ 3 - x ^ 2` vanishes exactly at `0` and at `1`. -/
theorem Real.cube_sub_sq_eq_zero_iff (x : ℝ) : x ^ 3 - x ^ 2 = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have h' : x ^ 2 * (x - 1) = 0 := by ring_nf; ring_nf at h; linarith
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl ((pow_eq_zero_iff two_ne_zero).1 h0)
    · exact Or.inr (sub_eq_zero.1 h1)
  · rintro (rfl | rfl) <;> norm_num

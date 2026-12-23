/-
Exponentials of elements of degree one of a graded completion along a function on a manifold,
and coefficients of words in the free algebra.
-/
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.Lemmas.KZAssociator.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Exponentials of elements of degree one along a function

For an element `c` of degree one of a graded algebra over the complex numbers and a complex
number `s`, the exponential `exp (s c)` in the graded completion has the term `s ^ d c ^ d / d!`
in degree `d`.  This file records these terms, the terms of `c * exp (s c)`, the differential of
a term along a function `s = f x` on a manifold, and the coefficients of words in the free
algebra as linear functionals.
-/

namespace GradedCompletion

open scoped Manifold

section Exp

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The term of degree `d` of `exp (s c)`, for `c` of degree one, is `s ^ d c ^ d / d!`. -/
theorem component_exp_smul_ofHomogeneous_one (c : 𝒜 1) (s : ℂ) (d : ℕ) :
    component 𝒜 d (exp (s • ofHomogeneous 𝒜 1 c)) =
      ((d.factorial : ℂ)⁻¹ * s ^ d) • (c : A) ^ d := by
  rw [← map_smul, component_exp_ofHomogeneous_one, Submodule.coe_smul, smul_pow, smul_smul]
  congr 1
  simp

/-- The term of degree `d + 1` of `c * exp (s c)`, for `c` of degree one, is
`s ^ d c ^ (d + 1) / d!`. -/
theorem component_succ_ofHomogeneous_one_mul_exp (c : 𝒜 1) (s : ℂ) (d : ℕ) :
    component 𝒜 (d + 1) (ofHomogeneous 𝒜 1 c * exp (s • ofHomogeneous 𝒜 1 c)) =
      ((d.factorial : ℂ)⁻¹ * s ^ d) • (c : A) ^ (d + 1) := by
  rw [KZAssociator.component_ofHomogeneous_one_mul, component_exp_smul_ofHomogeneous_one,
    mul_smul_comm, pow_succ']

end Exp

section Derivative

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- The differential of `f ^ (d + 1) / (d + 1)!` times a constant, for a complex-valued function
`f` on a manifold, is `f ^ d / d!` times the constant times the differential of `f`. -/
theorem hasMFDerivAt_inv_factorial_mul_pow_succ {f : X → ℂ} {x : X}
    {f' : TangentSpace I x →L[ℝ] ℂ} (hf : HasMFDerivAt I 𝓘(ℝ, ℂ) f x f') (K : ℂ) (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => (((d + 1).factorial : ℂ)⁻¹ * f y ^ (d + 1)) * K) x
      ((((d.factorial : ℂ)⁻¹ * f x ^ d) * K) • f') := by
  have h1 : HasDerivAt (fun s : ℂ => (((d + 1).factorial : ℂ)⁻¹ * s ^ (d + 1)) * K)
      (((d.factorial : ℂ)⁻¹ * f x ^ d) * K) (f x) := by
    have h := HasDerivAt.mul_const
      (HasDerivAt.const_mul (((d + 1).factorial : ℂ)⁻¹) (hasDerivAt_pow (d + 1) (f x))) K
    have key : ((d + 1).factorial : ℂ)⁻¹ * (((d + 1 : ℕ) : ℂ) * f x ^ (d + 1 - 1)) * K =
        (d.factorial : ℂ)⁻¹ * f x ^ d * K := by
      have hd : ((d.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have hd1 : (((d : ℂ) + 1)) ≠ 0 := Nat.cast_add_one_ne_zero d
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [key] at h
    exact h
  have h2 := h1.hasFDerivAt.restrictScalars ℝ
  have h3 := (hasMFDerivAt_iff_hasFDerivAt.2 h2).comp x hf
  refine h3.congr_mfderiv ?_
  ext v
  change (f' v : ℂ) * ((d.factorial : ℂ)⁻¹ * f x ^ d * K) =
    ((d.factorial : ℂ)⁻¹ * f x ^ d * K) * (f' v : ℂ)
  exact mul_comm _ _

/-- A complex-valued function on the real line that is differentiable at `t` as a map of
manifolds, with differential `∑ k_j η_j`, has the derivative `∑ k_j η_j(1)` at `t`. -/
theorem hasDerivAt_of_mfderiv_eq_sum {p : ℕ} {g : ℝ → ℂ} {t : ℝ} (k : Fin p → ℂ)
    (η : Fin p → ℝ →L[ℝ] ℂ) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t)
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t = ∑ j, k j • η j) :
    HasDerivAt g (∑ j, k j * η j 1) t := by
  have h1 := hd.hasMFDerivAt
  rw [h] at h1
  have h2 : HasFDerivAt g (∑ j, k j • η j : ℝ →L[ℝ] ℂ) t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h3 : (∑ j, k j • η j : ℝ →L[ℝ] ℂ) 1 = ∑ j, k j * η j 1 := by
    simp
  rw [← h3]
  exact hasFDerivAt_iff_hasDerivAt.1 h2

/-- A complex-valued function on the real line with the value `0` before `0` and a constant
value `K` from `0` on has the differential zero at every point: at the jump this is the value
given to the differential of a function that is not differentiable. -/
theorem mfderiv_eq_zero_of_step {g : ℝ → ℂ} (K : ℂ) (hg : ∀ t, g t = if 0 ≤ t then K else 0)
    (x : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 : g =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [hg t, if_neg (not_le.2 ht)]
    exact ((hasMFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq h1).mfderiv
  · by_cases hK : K = 0
    · have h1 : g = fun _ => (0 : ℂ) := by
        funext t
        rw [hg t, hK, ite_self]
      rw [h1]
      exact mfderiv_const
    · refine mfderiv_zero_of_not_mdifferentiableAt fun hd => hK ?_
      have hc : Filter.Tendsto g (nhdsWithin x (Set.Iio x)) (nhds (g x)) :=
        hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Filter.Tendsto g (nhdsWithin x (Set.Iio x)) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hg t, if_neg (not_le.2 (hx ▸ ht))]
      have h2 := tendsto_nhds_unique hc h0
      rwa [hg x, if_pos hx.ge] at h2
  · have h1 : g =ᶠ[nhds x] fun _ => K := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [hg t, if_pos (le_of_lt ht)]
    exact ((hasMFDerivAt_const K x).congr_of_eventuallyEq h1).mfderiv

end Derivative

end GradedCompletion

namespace FreeAlgebra

variable (K : Type*) [CommSemiring K] {X : Type*}

/-- The variable `i` of the free algebra, as an element of degree one. -/
def gradedι (i : X) : gradedPart K X 1 :=
  ⟨ι K i, by
    rw [gradedPart, pow_one]
    exact Submodule.subset_span ⟨i, rfl⟩⟩

/-- The degree-one element `gradedι K i`, read in the free algebra, is the variable `ι K i`. -/
@[simp]
theorem coe_gradedι (i : X) : (gradedι K i : FreeAlgebra K X) = ι K i :=
  rfl

/-- The coefficient of the word `w`, as a linear functional on the free algebra. -/
noncomputable def wordCoord (w : FreeMonoid X) : FreeAlgebra K X →ₗ[K] K :=
  (basisFreeMonoid K X).coord w

/-- The coefficient of the word `w` in the product of the letters of `w` is `1`. -/
theorem wordCoord_lift_self (w : FreeMonoid X) : wordCoord K w (FreeMonoid.lift (ι K) w) = 1 := by
  rw [wordCoord, ← basisFreeMonoid_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- The coefficient of the word `w` in the product of the letters of another word is `0`. -/
theorem wordCoord_lift_of_ne {w v : FreeMonoid X} (h : v ≠ w) :
    wordCoord K w (FreeMonoid.lift (ι K) v) = 0 := by
  rw [wordCoord, ← basisFreeMonoid_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The coefficient of the empty word in `1` is `1`. -/
@[simp]
theorem wordCoord_one_one : wordCoord K 1 (1 : FreeAlgebra K X) = 1 := by
  have h := wordCoord_lift_self K (1 : FreeMonoid X)
  rwa [map_one] at h

/-- The coefficient of the one-letter word `i` in the variable `k` is `1` if `k = i` and `0`
otherwise. -/
@[simp]
theorem wordCoord_of_ι [DecidableEq X] (i k : X) :
    wordCoord K (FreeMonoid.of i) (ι K k) = if k = i then 1 else 0 := by
  rw [← FreeMonoid.lift_eval_of (ι K) k]
  split_ifs with h
  · rw [h, wordCoord_lift_self]
  · exact wordCoord_lift_of_ne K fun h' => h (FreeMonoid.of_injective h')

/-- The coefficient of the two-letter word `i j` in the product of the variables `k` and `l` is
`1` if `k = i` and `l = j`, and `0` otherwise. -/
@[simp]
theorem wordCoord_of_mul_of_ι_mul_ι [DecidableEq X] (i j k l : X) :
    wordCoord K (FreeMonoid.of i * FreeMonoid.of j) (ι K k * ι K l) =
      if k = i ∧ l = j then 1 else 0 := by
  rw [← FreeMonoid.lift_eval_of (ι K) k, ← FreeMonoid.lift_eval_of (ι K) l, ← map_mul]
  split_ifs with h
  · rw [h.1, h.2, wordCoord_lift_self]
  · refine wordCoord_lift_of_ne K fun h' => h ?_
    have h'' := congrArg FreeMonoid.toList h'
    simpa using h''

end FreeAlgebra

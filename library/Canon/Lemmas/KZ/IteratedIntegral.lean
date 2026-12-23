import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Linear differential equations on a line and pure tensors

Lemmas for the parallel transport of a connection `d - ℏ ∑_p c_p(s) Ω_p ds` on a line, as the
tests and the counter-proofs of `Canon.KZ.Monodromy` use them.

* `IteratedIntegral.eq_of_forall_dual_apply_eq`,
  `IteratedIntegral.eq_of_forall_dual_hasDerivAt_zero`: linear forms separate the points of a
  complex vector space, and a function whose images under all linear forms have derivative zero
  is constant.
* `IteratedIntegral.eq_of_hasDerivAt_of_eq_zero`, `IteratedIntegral.eq_exp_mul_of_hasDerivAt`:
  uniqueness for scalar equations on the line, and the solutions of `f' = c f`.
* `IteratedIntegral.hasDerivAt_circle`: the velocity of a point moving on a circle.
* `IteratedIntegral.mapMultilinear_update_tprod`, `IteratedIntegral.coordProd`,
  `IteratedIntegral.entryProd`: an endomorphism acting on one factor of a pure tensor, and the
  linear forms that multiply coordinates of the factors of a pure tensor.
-/

open scoped Nat

namespace IteratedIntegral

section Equation

/-- Linear forms separate the points of a complex vector space. -/
theorem eq_of_forall_dual_apply_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {x y : M}
    (h : ∀ ξ : M →ₗ[ℂ] ℂ, ξ x = ξ y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ξ
  rw [map_sub, h ξ, sub_self]

/-- A function on the line with values in a complex vector space is constant as soon as all its
scalar components have derivative zero. -/
theorem eq_of_forall_dual_hasDerivAt_zero {M : Type*} [AddCommGroup M] [Module ℂ M] (G : ℝ → M)
    (h : ∀ (ξ : M →ₗ[ℂ] ℂ) (s : ℝ), HasDerivAt (fun u => ξ (G u)) 0 s) (s : ℝ) : G s = G 0 := by
  refine eq_of_forall_dual_apply_eq fun ξ => ?_
  exact is_const_of_deriv_eq_zero (fun u => (h ξ u).differentiableAt) (fun u => (h ξ u).deriv) s 0

/-- Two complex functions on the line with the same derivative and the same value at `0` are
equal. -/
theorem eq_of_hasDerivAt_of_eq_zero (f g f' : ℝ → ℂ) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hg : ∀ s, HasDerivAt g (f' s) s) (h0 : f 0 = g 0) (s : ℝ) : f s = g s := by
  have hd : ∀ u, HasDerivAt (f - g) 0 u := fun u => by
    simpa using (hf u).sub (hg u)
  have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simp only [Pi.sub_apply, h0, sub_self] at this
  exact sub_eq_zero.1 this

/-- A complex function on the line with `f' = c f` is `f 0` times the exponential of `c s`. -/
theorem eq_exp_mul_of_hasDerivAt (f : ℝ → ℂ) (c : ℂ) (h : ∀ s, HasDerivAt f (c * f s) s)
    (s : ℝ) : f s = Complex.exp (c * s) * f 0 := by
  have he : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-c * u))
      (Complex.exp (-c * u) * (-c)) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => -c * (u : ℂ)) (-c) u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul (-c)
    exact h1.cexp
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-c * u) * f u) 0 u := fun u => by
    have h2 := (he u).mul (h u)
    have h3 : Complex.exp (-c * u) * (-c) * f u + Complex.exp (-c * u) * (c * f u) = 0 := by
      ring
    rw [h3] at h2
    exact h2
  have hconst := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) s 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add]
  have h4 : c * (s : ℂ) + -c * (s : ℂ) = 0 := by ring
  rw [h4, Complex.exp_zero, one_mul]

end Equation

section Circle

/-- The derivative of `s ^ (m + 1) / (m + 1)!` is `s ^ m / m!`. -/
theorem hasDerivAt_pow_div_factorial (m : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ (m + 1) / ((m + 1)! : ℂ)) ((u : ℂ) ^ m / (m ! : ℂ)) u := by
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have h2 := (h1.pow (m + 1)).div_const ((m + 1)! : ℂ)
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hf : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have h3 : ((m + 1 : ℕ) : ℂ) * (u : ℂ) ^ (m + 1 - 1) * 1 / ((m + 1)! : ℂ) =
      (u : ℂ) ^ m / (m ! : ℂ) := by
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [← h3]
  exact h2

/-- The derivative of a point moving on a circle of diameter `2 / r` through the angle `π u`. -/
theorem hasDerivAt_circle (a σ r : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => a + (1 + σ * Complex.exp (Real.pi * Complex.I * u)) / r)
      (σ * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / r) s := by
  have h1 : HasDerivAt (fun u : ℝ => Real.pi * Complex.I * (u : ℂ)) (Real.pi * Complex.I) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Real.pi * Complex.I)
  have h2 : HasDerivAt (fun u : ℝ => Complex.exp (Real.pi * Complex.I * u))
      (Complex.exp (Real.pi * Complex.I * s) * (Real.pi * Complex.I)) s := h1.cexp
  have h3 := (((h2.const_mul σ).const_add 1).div_const r).const_add a
  have h4 : σ * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / r =
      σ * (Complex.exp (Real.pi * Complex.I * s) * (Real.pi * Complex.I)) / r := by ring
  rw [h4]
  exact h3

end Circle

section Tensor

open PiTensorProduct

open scoped TensorProduct

/-- An endomorphism acting on one factor of a pure tensor. -/
theorem mapMultilinear_update_tprod {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (i : ι) (A : Module.End ℂ V) (f : ι → V) :
    (PiTensorProduct.mapMultilinear ℂ (fun _ : ι => V) (fun _ : ι => V)).toLinearMap
        (fun _ => LinearMap.id) i A (tprod ℂ f) = tprod ℂ (Function.update f i (A (f i))) := by
  change PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i A) (tprod ℂ f) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The linear form on a tensor power of `ℂ^d` that multiplies chosen coordinates of the entries
of a pure tensor. -/
noncomputable def coordProd {d : ℕ} (n : ℕ) (c : Fin n → Fin d) :
    (⨂[ℂ] _ : Fin n, (Fin d → ℂ)) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap
    fun i => (LinearMap.proj (c i) : (Fin d → ℂ) →ₗ[ℂ] ℂ))

theorem coordProd_tprod {d : ℕ} (n : ℕ) (c : Fin n → Fin d) (f : Fin n → Fin d → ℂ) :
    coordProd n c (tprod ℂ f) = ∏ i, f i (c i) := by
  simp [coordProd]

/-- The linear form on a tensor power of `ℂ` that multiplies the entries of a pure tensor. -/
noncomputable def entryProd (n : ℕ) : (⨂[ℂ] _ : Fin n, ℂ) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)

theorem entryProd_tprod (n : ℕ) (f : Fin n → ℂ) : entryProd n (tprod ℂ f) = ∏ i, f i := by
  simp [entryProd]

end Tensor

end IteratedIntegral

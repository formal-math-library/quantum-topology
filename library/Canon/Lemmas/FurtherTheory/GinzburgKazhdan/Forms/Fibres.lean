/-
The weights of a linear form from its values at points.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Weights at points

Let `O` be a commutative algebra over `R` and `H` a domain over `R` with homomorphisms to a ring `K`
that separate its elements.  If the value at every such point of an `H`-valued form on an
`O`-module is a sum of functions on which `O` acts through the values of finitely many characters,
and one element of `O` separates these characters, then the form has its weights among them.

## Main results

* `mem_weightForms_of_forall_eval`: the weights of a form from its values.
-/

noncomputable section

open Polynomial

namespace FurtherTheory.GinzburgKazhdan

variable {R H O : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  {C : Type*} [AddCommGroup C] [Module R C] [Module O C] [IsScalarTower R O C]

/-- Precomposition with an operator, as a linear map. -/
def precompEnd (ξ : O) : Module.End H (C →ₗ[R] H) :=
  LinearMap.lcomp H H (Algebra.lsmul R R C ξ)

/-- The values of its powers. -/
theorem precompEnd_pow_apply (ξ : O) (n : ℕ) (z : C →ₗ[R] H) (c : C) :
    (precompEnd ξ ^ n) z c = z (ξ ^ n • c) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine (ih (ξ • c)).trans ?_
    rw [smul_smul, ← pow_succ]

variable {K T : Type*} [CommRing K] {ev : T → H →+* K}
  (hev : ∀ h, (∀ t, ev t h = 0) → h = 0) {F : Finset (O →ₐ[R] H)} {ξ : O}
  (hξ : Set.InjOn (fun χ : O →ₐ[R] H ↦ χ ξ) F) {z : C →ₗ[R] H} {y : T → (O →ₐ[R] H) → C → K}
  (hy : ∀ t χ (x : O) c, y t χ (x • c) = ev t (χ x) * y t χ c)
  (hz : ∀ t c, ev t (z c) = ∑ χ ∈ F, y t χ c)

include hy hz in
/-- The values of a polynomial in an operator. -/
theorem eval_aeval_precompEnd (p : H[X]) (t : T) (c : C) :
    ev t (aeval (precompEnd ξ) p z c) = ∑ χ ∈ F, ev t (p.eval (χ ξ)) * y t χ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [eval_add, map_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.smul_apply,
      precompEnd_pow_apply, smul_eq_mul, map_mul, hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [hy, eval_monomial, map_mul, map_pow, mul_assoc]

include hev hξ hy hz in
/-- **The weights of a form from its values at points.** -/
theorem mem_weightForms_of_forall_eval [IsDomain H] : z ∈ weightForms C F := by
  classical
  let P (χ : O →ₐ[R] H) : H[X] := ∏ ψ ∈ F.erase χ, (X - Polynomial.C (ψ ξ))
  have hP (χ φ : O →ₐ[R] H) : (P χ).eval (φ ξ) = ∏ ψ ∈ F.erase χ, (φ ξ - ψ ξ) := by
    simp [P, eval_prod]
  have hP0 : ∀ χ ∈ F, (P χ).eval (χ ξ) ≠ 0 := fun χ hχ ↦ by
    rw [hP, Finset.prod_ne_zero_iff]
    exact fun ψ hψ ↦ sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hψ).1
      (hξ hχ (Finset.mem_erase.1 hψ).2 h).symm
  have hw : ∀ χ ∈ F, ∀ t c, ev t (aeval (precompEnd ξ) (P χ) z c) =
      ev t ((P χ).eval (χ ξ)) * y t χ c := fun χ hχ t c ↦ by
    rw [eval_aeval_precompEnd hy hz, Finset.sum_eq_single χ (fun φ hφ hne ↦ by
      rw [hP, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hφ⟩) (sub_self _), map_zero, zero_mul])
      fun h ↦ absurd hχ h]
  refine mem_weightForms_of_smul_mem (a := ∏ χ ∈ F, (P χ).eval (χ ξ))
    (Finset.prod_ne_zero_iff.2 hP0) ?_
  have h : (∏ χ ∈ F, (P χ).eval (χ ξ)) • z =
      ∑ χ ∈ F, (∏ ψ ∈ F.erase χ, (P ψ).eval (ψ ξ)) • aeval (precompEnd ξ) (P χ) z := by
    refine LinearMap.ext fun c ↦ sub_eq_zero.1 (hev _ fun t ↦ ?_)
    rw [map_sub, sub_eq_zero, LinearMap.smul_apply, smul_eq_mul, map_mul, hz, LinearMap.sum_apply,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, hw χ hχ, ← mul_assoc, ← map_mul,
      Finset.prod_erase_mul _ _ hχ]
  rw [h]
  refine sum_mem fun χ hχ ↦ Submodule.smul_mem _ _ (eigenforms_le_weightForms hχ fun x c ↦
    sub_eq_zero.1 (hev _ fun t ↦ ?_))
  rw [map_sub, sub_eq_zero, map_mul, hw χ hχ, hw χ hχ, hy, mul_left_comm]

end FurtherTheory.GinzburgKazhdan

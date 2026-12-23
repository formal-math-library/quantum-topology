/-
Pullback of polynomials along linear maps, and invariants of linear actions on polynomials.
-/
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial functions and linear maps

A linear map `j : (κ → k) → (ι → k)` pulls polynomials in the coordinates `ι` back to polynomials
in the coordinates `κ`, respecting degrees.  For a linear action of a group on `ι → k` over an
infinite field the polynomials whose functions are invariant form a subalgebra, stable under
taking homogeneous components.

## Main definitions

* `MvPolynomial.linearPullback j`: the pullback along `j`.
* `MvPolynomial.pointInvariants ρ`: the invariant polynomials of a representation.
-/

namespace MvPolynomial

variable {k : Type*} [Field k] {ι κ σ : Type*}

/-- Evaluation of a substituted polynomial. -/
theorem eval_aeval_apply (Φ : ι → MvPolynomial σ k) (z : σ → k) (F : MvPolynomial ι k) :
    eval z (aeval Φ F) = eval (fun i => eval z (Φ i)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]
  | mul_X F i hF => rw [map_mul, map_mul, map_mul, hF, aeval_X, eval_X]

variable [Fintype κ]

open scoped Classical in
/-- The pullback of polynomials along a linear map of coordinate spaces. -/
noncomputable def linearPullback (j : (κ → k) →ₗ[k] (ι → k)) :
    MvPolynomial ι k →ₐ[k] MvPolynomial κ k :=
  aeval fun i => Matrix.toMvPolynomial (LinearMap.toMatrix' j) i

/-- The pullback of a polynomial is the composite function. -/
@[simp]
theorem eval_linearPullback (j : (κ → k) →ₗ[k] (ι → k)) (x : κ → k) (F : MvPolynomial ι k) :
    eval x (linearPullback j F) = eval (j x) F := by
  classical
  rw [linearPullback, eval_aeval_apply]
  refine congrArg (fun v => eval v F) (_root_.funext fun i => ?_)
  rw [Matrix.toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec]

/-- The pullback along a linear map respects degrees. -/
theorem IsHomogeneous.linearPullback {d : ℕ} {F : MvPolynomial ι k} (hF : F.IsHomogeneous d)
    (j : (κ → k) →ₗ[k] (ι → k)) : (MvPolynomial.linearPullback j F).IsHomogeneous d := by
  classical
  rw [← one_mul d]
  exact hF.aeval _ fun i => Matrix.toMvPolynomial_isHomogeneous (LinearMap.toMatrix' j) i

/-- The pullback along a linear map commutes with homogeneous components. -/
theorem homogeneousComponent_linearPullback (j : (κ → k) →ₗ[k] (ι → k)) (d : ℕ)
    (F : MvPolynomial ι k) :
    homogeneousComponent d (linearPullback j F) = linearPullback j (homogeneousComponent d F) := by
  conv_lhs => rw [← sum_homogeneousComponent F, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun i _ => homogeneousComponent_of_mem
    ((homogeneousComponent_isHomogeneous i F).linearPullback j)]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero d F (by simpa using h), map_zero]

variable [Fintype ι] {Γ : Type*} [Monoid Γ]

omit [Fintype κ] [Fintype ι] in
/-- The polynomials whose functions are invariant under a representation. -/
noncomputable def pointInvariants (ρ : Representation k Γ (ι → k)) :
    Subalgebra k (MvPolynomial ι k) where
  carrier := {F | ∀ g v, eval (ρ g v) F = eval v F}
  mul_mem' hF hG g v := by rw [map_mul, map_mul, hF g v, hG g v]
  add_mem' hF hG g v := by rw [map_add, map_add, hF g v, hG g v]
  algebraMap_mem' c g v := by simp

omit [Fintype κ] [Fintype ι] in
/-- Membership in the invariant polynomials. -/
theorem mem_pointInvariants {ρ : Representation k Γ (ι → k)} {F : MvPolynomial ι k} :
    F ∈ pointInvariants ρ ↔ ∀ g v, eval (ρ g v) F = eval v F :=
  Iff.rfl

omit [Fintype κ] in
/-- Over an infinite field an invariant polynomial is fixed by the pullbacks of the action. -/
theorem linearPullback_eq_self [Infinite k] {ρ : Representation k Γ (ι → k)}
    {F : MvPolynomial ι k} (hF : F ∈ pointInvariants ρ) (g : Γ) : linearPullback (ρ g) F = F :=
  funext fun v => by rw [eval_linearPullback, hF g v]

omit [Fintype κ] in
/-- The homogeneous components of an invariant polynomial are invariant. -/
theorem homogeneousComponent_mem_pointInvariants [Infinite k] {ρ : Representation k Γ (ι → k)}
    {F : MvPolynomial ι k} (hF : F ∈ pointInvariants ρ) (d : ℕ) :
    homogeneousComponent d F ∈ pointInvariants ρ := fun g v => by
  rw [← eval_linearPullback, ← homogeneousComponent_linearPullback, linearPullback_eq_self hF]

end MvPolynomial

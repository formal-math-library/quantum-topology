import Mathlib.RingTheory.FinitePresentation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The zero locus of an affine map of free modules

The solutions of an inhomogeneous system of linear equations form an affine scheme of finite
presentation: the functor sending an `R`-algebra `A` to the vectors `v` in `A^σ` with `M v = c`
is represented by a quotient of a polynomial ring. Over a chart of the stack of bundles on a
curve, connections on the universal bundle are such solutions for a two-term complex computing
the cohomology of the adjoint bundle tensored with differentials.

## Main results

* `MvPolynomial.affineZeroLocusEquiv`: the points of the quotient.
* `MvPolynomial.affineZeroLocus_finitePresentation`: it is of finite presentation.
-/

open scoped Matrix

namespace MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {σ τ : Type*} [Fintype σ]
  (M : Matrix τ σ R) (c : τ → R)

/-- Evaluation of an affine linear polynomial. -/
theorem aeval_affine (v : σ → A) (j : τ) :
    aeval v ((∑ i, C (M j i) * X i) - C (c j)) =
      ((M.map (algebraMap R A)) *ᵥ v) j - algebraMap R A (c j) := by
  simp [Matrix.mulVec, dotProduct, aeval_def]

/-- The points of the quotient by the equations `M v = c` are the solutions. -/
noncomputable def affineZeroLocusEquiv :
    ((MvPolynomial σ R ⧸
        Ideal.span (Set.range fun j => (∑ i, C (M j i) * X i) - C (c j))) →ₐ[R] A) ≃
      {v : σ → A // M.map (algebraMap R A) *ᵥ v = algebraMap R A ∘ c} where
  toFun F := ⟨fun i => F (Ideal.Quotient.mk _ (X i)), by
    funext j
    refine sub_eq_zero.1 ?_
    rw [Function.comp_apply, ← aeval_affine]
    have : aeval (fun i => F (Ideal.Quotient.mk _ (X i))) =
        F.comp (Ideal.Quotient.mkₐ R _) := algHom_ext fun i => by simp
    rw [this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j)), map_zero]⟩
  invFun v := Ideal.Quotient.liftₐ _ (aeval v.1) fun p hp => by
    refine (Ideal.span_le (I := RingHom.ker (aeval v.1))).2 ?_ hp
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, aeval_affine, v.2, -map_sub]
  left_inv F := by
    refine Ideal.Quotient.algHom_ext R (algHom_ext fun i => ?_)
    exact aeval_X _ i
  right_inv v := by
    ext i
    exact aeval_X _ i

/-- The solution scheme of finitely many affine equations is of finite presentation. -/
theorem affineZeroLocus_finitePresentation [Finite τ] :
    Algebra.FinitePresentation R
      (MvPolynomial σ R ⧸ Ideal.span (Set.range fun j => (∑ i, C (M j i) * X i) - C (c j))) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))

end MvPolynomial

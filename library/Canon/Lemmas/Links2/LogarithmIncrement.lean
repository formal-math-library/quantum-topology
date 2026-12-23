/-
The change of the logarithm along a simplex, from any logarithm on the simplex.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Published2.LogarithmChange

/-!
# The change of the logarithm along a simplex

The change of the logarithm of a function without zeros along a singular simplex is the difference
of the values of any continuous logarithm at the two vertices.

## Main result

* `Published2.LogarithmChange.alongChain_eq_sub`: the value on the chain of a singular simplex.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped unitInterval

namespace Published2.LogarithmChange

/-- The change of the logarithm of `f` along a singular 1-simplex `s` is `L v₁ - L v₀` for every
continuous logarithm `L` of `f ∘ s` on the simplex with the vertices `v₀` and `v₁`. -/
theorem alongChain_eq_sub {X : Type u} [TopologicalSpace X] (f : C(X, {z : ℂ // z ≠ 0}))
    (s : C(stdSimplex ℝ (Fin 2), X)) (L : C(stdSimplex ℝ (Fin 2), ℂ))
    (h : ∀ x, Complex.exp (L x) = f (s x)) :
    alongChain f (simplexChain s) = L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0) := by
  let e : C(I, stdSimplex ℝ (Fin 2)) := stdSimplexHomeomorphUnitInterval.symm
  have h0 : e 0 = stdSimplex.vertex 0 :=
    (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_zero.symm
  have h1 : e 1 = stdSimplex.vertex 1 :=
    (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_one.symm
  refine (singularChainEval_simplexChain _ s).trans ?_
  refine (Winding.logChange_eq_sub (γ := f.comp (s.comp e)) (l := L.comp e) (by fun_prop)
    fun t => h (e t)).trans ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h0, h1]

end Published2.LogarithmChange

/-
Residual fields of a polarised manifold that are functions.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Residual functions

In degree zero a class of relative cohomology is a single function, so every gauge fixing represents
it by this function.  The product of a form with the restriction of a function to the boundary is
the multiple of the form.

## Main results

* `FurtherNotions.BVBFV.repA_zero`, `FurtherNotions.BVBFV.repB_zero`
* `FurtherNotions.BVBFV.wedgeForms_pullback_functionForm`
-/

open Module
open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A gauge fixing represents a class of functions in `H(M, ∂₁M)` by its function. -/
theorem repA_zero (G : GaugeFixing P) (c : P.closedA 0) : G.repA 0 (P.classA 0 c) = c := by
  have h := (Submodule.Quotient.eq _).1 (G.classA_repA 0 (P.classA 0 c))
  refine sub_eq_zero.1 (Subtype.ext (Subtype.ext ?_))
  simpa [Manifold.relativeExactForms] using h

/-- A gauge fixing represents a class of functions in `H(M, ∂₂M)` by its function. -/
theorem repB_zero (G : GaugeFixing P) (c : P.closedB 0) : G.repB 0 (P.classB 0 c) = c := by
  have h := (Submodule.Quotient.eq _).1 (G.classB_repB 0 (P.classB 0 c))
  refine sub_eq_zero.1 (Subtype.ext (Subtype.ext ?_))
  simpa [Manifold.relativeExactForms] using h

/-- The product of a form on the boundary with the restriction of a function. -/
theorem wedgeForms_pullback_functionForm (f : P.M → ℝ) {q : ℕ}
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.wedgeForms β (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (Manifold.functionForm (𝓡∂ (n + 1)) f)) = fun y => f (P.incl y) • β y := by
  funext y
  ext v
  refine (Manifold.WedgeAlgebra.wedgeAt_comm (E := EuclideanSpace ℝ (Fin n)) _ _ v).trans ?_
  refine (congrArg _ (Manifold.LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin n))
    _ _ _)).trans ?_
  rw [mul_zero, pow_zero, one_smul]
  exact congrArg (f (P.incl y) * β y ·) (funext fun i => rfl)

end FurtherNotions.BVBFV

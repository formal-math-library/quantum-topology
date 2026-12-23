/-
The refined Chern–Simons values of torus knots as values of the double affine Hecke algebra.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.ModularAction

/-!
# The vacuum expectation of an operator of the double affine Hecke algebra

The vacuum expectation of the operator of an element of the double affine Hecke algebra is the
evaluation of that element.  So the knot operators have the DAHA-Jones values.

## Main results

* `FurtherTheorems.RefinedTorusKnots.vacuumExpectation_eq_evaluation`: the vacuum expectation.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- **The vacuum expectation of the operator of `H` is the evaluation of `H`.** -/
theorem vacuumExpectation_eq_evaluation (hL : IsRefinedLevel n k β r v)
    (hb : IsTorusBasis k r v B P b) {H : DAHA.TypeA.Algebra n (r ^ 2) v}
    {μ : YoungDiagram} {m l : ℤ} {A : Module.End ℂ (TorusSpace n r v)}
    (hW : FurtherNotions.RefinedTorusKnots.IsKnotOperator hL hb μ m l A) (hA : ActsOnTorusSpace H A) :
    vacuumExpectation hW = evaluation n (r ^ 2) v H := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨S, -, -, hS, -, -, hrow⟩ := exists_refinedS_unit hb hL hE
  obtain ⟨g, hg, hAg⟩ := hA 1
  rw [vacuumExpectation, ← hS, hAg, hrow, hrow, Subalgebra.coe_one, map_one, div_one, hg,
    Subalgebra.coe_one]
  rfl

end FurtherTheorems.RefinedTorusKnots

end

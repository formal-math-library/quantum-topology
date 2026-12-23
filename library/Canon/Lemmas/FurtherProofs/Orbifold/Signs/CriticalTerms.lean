/-
The linearised equation of instantons over the cylinder at a non-degenerate critical connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StructureAlgebra

/-!
# Critical connections over the cylinder

A critical connection of the perturbed Chern-Simons function over a closed three-orbifold is a
constant instanton over the cylinder.  If it is non-degenerate, then the linearised equation is an
isomorphism, because the Hessian is symmetric and bounded below.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.isInvertible_line_limitTerm`
-/

open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction Quaternion
open MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (hessianMap_hessianMap hessianSymbol imaginary inner_hessianMap pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum I}

/-- **The linearised equation** at a non-degenerate connection is an isomorphism. -/
theorem isInvertible_line_limitTerm [Nonempty N.Slice] {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : N.bundle.IsConnection A) (hi : ∀ u, N.term.hessian hA u = 0 → u = 0) :
    (N.line (.const ℝ (N.term.limitTerm hA))).IsInvertible := by
  have h := N.bundle.isParallelSymbol_imaginaryPairs
  let γ (i : Fin 3) : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) :=
      (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)
  have hs i p q : ⟪γ i p, q⟫ = -⟪p, γ i q⟫ := inner_hessianMap i p.1 q.1
  have hcl i j p : γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p :=
    Subtype.ext (hessianMap_hessianMap i j p.1)
  obtain ⟨-, c, hc, hgap⟩ := (SliceTerm.solvableOperator_hessian (S := N.term) hA).exists_gap hi
  refine isInvertible_line (h.isInvertible_evolution_of_symmetric hs hcl (fun x y => ?_) hc
    fun u => ?_)
  · refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun u v => ?_
    rw [N.term.limitTerm_coe, N.term.limitTerm_coe, Completion.inner_coe, Completion.inner_coe,
      inner_sub_left, inner_sub_right]
    exact congrArg₂ (· - ·) (SliceTerm.isSymmetric_hessian hA u v) (h.isSymmetric_operator hs u v)
  · rw [N.term.limitTerm_coe, ← Completion.coe_add, add_sub_cancel, Completion.norm_coe]
    exact hgap u

end SliceDatum

end FurtherProofs.Orbifold

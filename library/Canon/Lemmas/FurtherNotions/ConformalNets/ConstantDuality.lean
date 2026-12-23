/-
Full dualizability of the constant nets of functions.
-/
import Canon.Lemmas.ConformalNet.Duality.Centre
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantEvaluation

/-!
# Full dualizability of the constant nets

The constant net of the functions on a set is fully dualizable exactly when the set is finite. For
an infinite set the evaluation and coevaluation defects still have adjoints on both sides, but no
adjunction of an evaluation defect has a dualizable unit: the condition on units and counits is the
only one that fails.

## Main results

* `FurtherNotions.ConformalNets.isEvaluation_evaluation`,
  `FurtherNotions.ConformalNets.isCoevaluation_coevaluation`: the two defects.
* `FurtherNotions.ConformalNets.not_isDualizable_unit`: the unit for an infinite set.
* `FurtherNotions.ConformalNets.isFullyDualizable_constantNet_iff`: full dualizability.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable (ι : Type) [DecidableEq ι]

/-- The functions on pairs are the tensor product with the opposite net. -/
def tensorSquare :
    Net.TensorProduct (constantNet ι) (constantNet ι).reverse (constantNet (ι × ι)) where
  iso _ := .ofEquiv (productEquiv ι ι).symm
  bijective _ := (productEquiv ι ι).symm.bijective
  map_left _ _ _ h := h
  map_right _ _ _ h := h

/-- The functions on pairs are the tensor product of the opposite net with the net. -/
def tensorSquare' :
    Net.TensorProduct (constantNet ι).reverse (constantNet ι) (constantNet (ι × ι)) where
  iso _ := .ofEquiv (productEquiv ι ι).symm
  bijective _ := (productEquiv ι ι).symm.bijective
  map_left _ _ _ h := h
  map_right _ _ _ h := h

/-- The functions on the diagonal are the evaluation defect. -/
theorem isEvaluation_evaluation : (constantNet ι).IsEvaluation (tensorSquare ι) (evaluation ι) :=
  ⟨fun _ => .id _, fun _ => Function.bijective_id, fun _ _ _ _ => rfl,
    fun {K _} _ _ _ z x h => by
      rw [show z = productEquiv ι ι (leftFactor _ x) from
        (productEquiv ι ι).symm_apply_eq.1 h]
      exact restrict_diagonal_left x K,
    fun {K _} _ _ _ z y h => by
      rw [show z = productEquiv ι ι (rightFactor _ y) from
        (productEquiv ι ι).symm_apply_eq.1 h]
      exact restrict_diagonal_right y K⟩

/-- The functions on the diagonal are the coevaluation defect. -/
theorem isCoevaluation_coevaluation :
    (constantNet ι).IsCoevaluation (tensorSquare' ι) (coevaluation ι) :=
  ⟨fun _ => .id _, fun _ => Function.bijective_id, fun _ _ _ _ => rfl,
    fun {K _} _ _ _ z x h => by
      rw [show z = productEquiv ι ι (leftFactor _ x) from
        (productEquiv ι ι).symm_apply_eq.1 h]
      exact restrict_diagonal_left x K,
    fun {K _} _ _ _ z y h => by
      rw [show z = productEquiv ι ι (rightFactor _ y) from
        (productEquiv ι ι).symm_apply_eq.1 h]
      exact restrict_diagonal_right y K⟩

/-- The functions on a finite set are a fully dualizable net. -/
theorem isFullyDualizable_constantNet [Finite ι] : (constantNet ι).IsFullyDualizable :=
  ⟨_, _, tensorSquare ι, tensorSquare' ι, evaluation ι, coevaluation ι, coevaluation ι,
    evaluation ι, evaluationAdjunction ι, coevaluationAdjunction ι, coevaluationAdjunction ι,
    evaluationAdjunction ι, isEvaluation_evaluation ι, isCoevaluation_coevaluation ι,
    isDefect_functionDefect _ _, isDefect_functionDefect _ _, isDefect_functionDefect _ _,
    isDefect_functionDefect _ _,
    ⟨isDualizable_unit_evaluationAdjunction ι, isDualizable_counit_evaluationAdjunction ι⟩,
    ⟨isDualizable_unit_coevaluationAdjunction ι, isDualizable_counit_coevaluationAdjunction ι⟩,
    ⟨isDualizable_unit_coevaluationAdjunction ι, isDualizable_counit_coevaluationAdjunction ι⟩,
    ⟨isDualizable_unit_evaluationAdjunction ι, isDualizable_counit_evaluationAdjunction ι⟩⟩

/-- **For an infinite set no evaluation defect has a right adjoint with a dualizable unit.** -/
theorem not_isDualizable_unit [Infinite ι] {T : Net}
    {τ : Net.TensorProduct (constantNet ι) (constantNet ι).reverse T}
    {r : BicolouredNet T Net.trivial} (hr : (constantNet ι).IsEvaluation τ r) (hd : r.IsDefect)
    {r' : BicolouredNet Net.trivial T} (a : BicolouredNet.Adjunction r r') :
    ¬ a.unit.IsDualizable := fun h => by
  have := h.finiteDimensional_rightCommutant
  have hc : FiniteDimensional ℂ (centreAlgebra (DiagonalOperators.diagonal ι)).toStarSubalgebra :=
    hr.finiteDimensional_centreAlgebra hd a
  rw [show centreAlgebra (DiagonalOperators.diagonal ι) = DiagonalOperators.diagonal ι from
    SetLike.ext fun x => (mem_centreAlgebra _).trans (by rw [commutant_diagonal, and_self])] at hc
  exact DiagonalOperators.not_finiteDimensional_diagonal hc

/-- **The functions on a set are a fully dualizable net exactly when the set is finite.** -/
theorem isFullyDualizable_constantNet_iff : (constantNet ι).IsFullyDualizable ↔ Finite ι := by
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, a, _, _, _, hr, _, hd, _, _, _, h, _⟩ => ?_,
    fun _ => isFullyDualizable_constantNet ι⟩
  by_contra hι
  have := not_finite_iff_infinite.1 hι
  exact not_isDualizable_unit ι hr hd a h.1

end FurtherNotions.ConformalNets

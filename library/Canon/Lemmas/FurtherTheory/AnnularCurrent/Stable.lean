/-
The chain operators of sl₂(∧) keep the cycles and the boundaries of the sutured differential.
-/
import Canon.Lemmas.Khovanov.AnnularAction
import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# The operators of `sl₂(∧)` descend to homology

By the relations of the parts of the Khovanov differential and of Lee's map, every operator
`KhovanovB.currentOperator` keeps the cycles and the boundaries of `∂₀`, on every annular diagram;
so does the value of `KhovanovB.chainAction` at the lift `(x, 0)` of an element `x`, which is this
operator.
-/

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every element of `sl₂(∧)` acts on the chains by an endomorphism that keeps cycles and
boundaries of the sutured differential. -/
theorem currentOperator_mem_stableEnd (A : AnnularPD) (x : SlTwoWedge) :
    currentOperator A x ∈ DifferentialModule.stableEnd (annularDifferential ℂ A) := by
  rw [currentOperator_eq_pairOperator]
  exact (annular_currentRelations ℂ (isAnnularWeight_arcSign A)).pairOperator_mem x

/-- The tensor product action of `sl₂` keeps the cycles and the boundaries of the sutured
differential. -/
theorem evenOperator_mem_stableEnd (A : AnnularPD)
    (a : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    evenOperator ℂ A a.1 ∈ DifferentialModule.stableEnd (annularDifferential ℂ A) := by
  simpa [currentOperator, slMatrix] using currentOperator_mem_stableEnd A (a, 0)

/-- The operators of `v₂` and `v₋₂`, and with them all their combinations with the commutator
`[e, v₋₂]`, keep the cycles and boundaries of the sutured differential. -/
theorem oddOperator_mem_stableEnd (A : AnnularPD) (p q r : ℂ) :
    p • raiseOperator A + q • lowerOperator A + r • middleOperator A ∈
      DifferentialModule.stableEnd (annularDifferential ℂ A) := by
  simpa [currentOperator, slEntry, slMatrix] using currentOperator_mem_stableEnd A
    (0, ⟨!![r, p; q, -r], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩)

/-- The operator of an element of `sl₂(∧)` carries cycles to cycles. -/
theorem currentOperator_mem_ker (A : AnnularPD) (x : SlTwoWedge)
    {z : EnhancedState A.toPD → ℂ} (hz : z ∈ LinearMap.ker (annularDifferential ℂ A)) :
    currentOperator A x z ∈ LinearMap.ker (annularDifferential ℂ A) :=
  (currentOperator_mem_stableEnd A x).1 hz

/-- The operator of an element of `sl₂(∧)` carries boundaries to boundaries. -/
theorem currentOperator_mem_range (A : AnnularPD) (x : SlTwoWedge)
    {z : EnhancedState A.toPD → ℂ} (hz : z ∈ LinearMap.range (annularDifferential ℂ A)) :
    currentOperator A x z ∈ LinearMap.range (annularDifferential ℂ A) :=
  (currentOperator_mem_stableEnd A x).2 hz

/-- The value of `Φ` at the lift of `x` is the operator of `x`. -/
theorem chainAction_lift (A : AnnularPD) (x : SlTwoWedge) :
    chainAction A (x, 0) = currentOperator A x := by
  simp [chainAction, currentOperator]

/-- The value of `Φ` at the lift of an element of `sl₂(∧)` carries cycles to cycles. -/
theorem chainAction_lift_mem_ker (A : AnnularPD) (x : SlTwoWedge)
    {z : EnhancedState A.toPD → ℂ} (hz : z ∈ LinearMap.ker (annularDifferential ℂ A)) :
    chainAction A (x, 0) z ∈ LinearMap.ker (annularDifferential ℂ A) :=
  chainAction_lift A x ▸ currentOperator_mem_ker A x hz

/-- The value of `Φ` at the lift of an element of `sl₂(∧)` carries boundaries to boundaries. -/
theorem chainAction_lift_mem_range (A : AnnularPD) (x : SlTwoWedge)
    {z : EnhancedState A.toPD → ℂ} (hz : z ∈ LinearMap.range (annularDifferential ℂ A)) :
    chainAction A (x, 0) z ∈ LinearMap.range (annularDifferential ℂ A) :=
  chainAction_lift A x ▸ currentOperator_mem_range A x hz

end FurtherTheory.AnnularCurrent

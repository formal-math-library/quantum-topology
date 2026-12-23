/-
Terms of lower order of operators of Dirac type over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Homotopy

/-!
# Terms of lower order over orbifolds

Sums of terms of lower order, compact operators and bounded fields of linear maps are terms of lower
order of an operator of Dirac type.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isLowerTerm_of_isCompactOperator`: compact operators.
* `FurtherProofs.Orbifold.MetricBundle.isLowerTerm_fieldMulL`: bounded fields.
-/

open scoped Manifold ContDiff ENNReal
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {b b' : F.jets →L[ℝ] Lp W 2 T.volume}

omit [I.Boundaryless] [FiniteDimensional ℝ W] in
theorem IsLowerTerm.add (hb : F.IsLowerTerm b) (hb' : F.IsLowerTerm b') :
    F.IsLowerTerm (b + b') where
  isCompactOperator_comp_jetSmul hθ hc :=
    (hb.isCompactOperator_comp_jetSmul hθ hc).add (hb'.isCompactOperator_comp_jetSmul hθ hc)
  isCompactOperator_lpSmul_comp hθ hc := by
    rw [ContinuousLinearMap.comp_add]
    exact (hb.isCompactOperator_lpSmul_comp hθ hc).add (hb'.isCompactOperator_lpSmul_comp hθ hc)

omit [I.Boundaryless] [FiniteDimensional ℝ W] in
/-- Compact operators are terms of lower order. -/
theorem isLowerTerm_of_isCompactOperator (hb : IsCompactOperator b) : F.IsLowerTerm b :=
  ⟨fun hθ _ => hb.comp_clm (F.jetSmul hθ), fun hθ _ => hb.clm_comp (lpSmul W hθ)⟩

omit [FiniteDimensional ℝ W] in
/-- Bounded fields of linear maps are terms of lower order. -/
theorem isLowerTerm_fieldMulL [T2Space X]
    {β : X → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume) :
    F.IsLowerTerm (fieldMulL T.volume β hβ ∘L F.jetValue) where
  isCompactOperator_comp_jetSmul hθ hc :=
    (F.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp (fieldMulL T.volume β hβ)
  isCompactOperator_lpSmul_comp hθ hc := by
    refine (congrArg IsCompactOperator (funext fun J => Lp.ext ?_)).mp
      ((F.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp (fieldMulL T.volume β hβ))
    refine (coeFn_fieldMulL hβ (F.jetValue (F.jetSmul hθ J))).trans
      (Filter.EventuallyEq.trans ?_
        (coeFn_lpSmul hθ (fieldMulL T.volume β hβ (F.jetValue J))).symm)
    filter_upwards [coeFn_jetValue_jetSmul hθ J, coeFn_fieldMulL hβ (F.jetValue J)] with x h1 h2
    rw [h1, h2, map_smul]

end FurtherProofs.Orbifold.MetricBundle

/-
Complex linear parts and operators which change over a four-orbifold, with exponential weights.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation

/-!
# Deformations of operators with a weight

A self-dual two-form of length one over a four-orbifold gives the complex linear part of an operator
on the imaginary forms.  The term of an exponential weight is complex linear, so that the complex
linear part of an operator with a weight is that of the operator, with the weight.  Also operators
which change along a function may take the weight before or after.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.complexPart_withWeight`: the complex linear
  part.
* `FurtherProofs.Orbifold.QuaternionBundle.switch_withWeight`: operators which change.
-/

open scoped Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm imaginarySymbol)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace TwoForm

variable (w : F.TwoForm)

/-- The weight is complex linear. -/
private theorem weightTerm_lpStructure {φ : M → ℝ} (hφ : T.IsExponent φ)
    (f : Lp (ImaginaryForm 4) 2 T.volume) : T.weightTerm imaginarySymbol hφ (w.lpStructure f) =
      w.lpStructure (T.weightTerm imaginarySymbol hφ f) := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_weightTerm imaginarySymbol hφ (w.lpStructure f),
    T.coeFn_weightTerm imaginarySymbol hφ f, w.coeFn_lpStructure f,
    w.coeFn_lpStructure (T.weightTerm imaginarySymbol hφ f)] with x h1 h2 h3 h4
  rw [h1, h4, h2, h3, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg, smul_neg, FurtherProofs.InstantonKnot.imaginarySymbol_imaginaryProduct, map_smul]

/-- The complex linear part of an operator with a weight. -/
theorem complexPart_withWeight {φ : M → ℝ} (hφ : T.IsExponent φ)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    w.complexPart (F.withWeight hφ L) = F.withWeight hφ (w.complexPart L) := by
  refine ContinuousLinearMap.ext fun K => ?_
  have h1 (f : Lp (ImaginaryForm 4) 2 T.volume) : w.lpStructure (w.lpStructure f) = -f :=
    DFunLike.congr_fun w.lpStructure_comp_self f
  have h2 : w.lpStructure (T.weightTerm imaginarySymbol hφ
      (F.imaginaryForms.jetValue (w.jetStructure K))) =
        -T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K) := by
    rw [w.jetValue_jetStructure, w.weightTerm_lpStructure, h1]
  show (2⁻¹ : ℝ) • (L K - T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K) -
    w.lpStructure (L (w.jetStructure K) - T.weightTerm imaginarySymbol hφ
      (F.imaginaryForms.jetValue (w.jetStructure K)))) = (2⁻¹ : ℝ) • (L K - w.lpStructure
        (L (w.jetStructure K))) - T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K)
  rw [map_sub, h2]
  module

end TwoForm

/-- An operator which changes to another one along a function, with a weight. -/
theorem switch_withWeight {φ θ : M → ℝ} (hφ : T.IsExponent φ) (hθ : T.IsBoundedCutoff θ)
    (L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.switch hθ (F.withWeight hφ L) (F.withWeight hφ C) = F.withWeight hφ (F.switch hθ L C) := by
  rw [switch, withWeight, withWeight, withWeight, sub_sub_sub_cancel_right, sub_right_comm, switch]

end FurtherProofs.Orbifold.QuaternionBundle

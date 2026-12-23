/-
The derivative of a perturbation on square-integrable forms, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections

/-!
# The linearised equation as an operator of Dirac type over orbifolds

The derivative of a perturbation has order zero, so it is a bounded operator on the forms of class
`L²`.  The linearised equation is an operator of Dirac type whose part of order zero is the sum of
this operator and of the bracket with the connection.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.valueDeriv`: the derivative of a perturbation on `L²`.

## Main results

* `FurtherProofs.Orbifold.Perturbation.toForm_valueDeriv`: its values at smooth forms.
* `FurtherProofs.Orbifold.Perturbation.exists_sliceDeriv_eq`: the linearised equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryBracket imaginaryPart imaginarySymbol toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  (P : Perturbation F) {C : ℝ≥0} (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C)

/-- **The derivative of a perturbation on forms of class `L²`.** -/
def valueDeriv : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  (P.jetDeriv hA hC 0).toLinearMap.extendOfNorm F.imaginaryForms.jetValue.toLinearMap

variable {P}

/-- The values at forms of class `L²_1`. -/
theorem valueDeriv_jetValue [T2Space M] [I.Boundaryless] (K : F.imaginaryForms.jets) :
    P.valueDeriv hA hC (F.imaginaryForms.jetValue K) = P.jetDeriv hA hC 0 K :=
  LinearMap.extendOfNorm_eq F.imaginaryForms.denseRange_jetValue
    ⟨_, norm_jetDeriv_apply_le hA hC 0⟩ K

/-- The values at smooth forms. -/
theorem toForm_valueDeriv [T2Space M] [I.Boundaryless] {K : F.imaginaryForms.jets}
    {v : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K.1 v) : ∀ᵐ x ∂T.volume,
      toForm (P.valueDeriv hA hC (F.imaginaryForms.jetValue K) x) =
        P.deriv A (fun y => toForm (v y)) x := by
  rw [valueDeriv_jetValue]
  have h := toForm_jetDeriv (P := P) hA hC (J := 0) .zero hK
  rwa [show (A + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A from
    funext fun y => (congrArg (A y + ·) (map_zero toForm)).trans (add_zero _)] at h

/-- **The linearised equation is an operator of Dirac type.** -/
theorem exists_sliceDeriv_eq [T2Space M] [I.Boundaryless] (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    ∃ h : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume,
      P.sliceDeriv hA hb hC 0 = F.imaginaryForms.diracOperator imaginarySymbol
        (fieldMulL T.volume _ h + P.valueDeriv hA hC) := by
  obtain ⟨h, e⟩ : ∃ h : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume,
      F.deformationOperator hA hb =
        F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ h) := ⟨_, rfl⟩
  refine ⟨h, ContinuousLinearMap.ext fun K => ?_⟩
  have h1 : P.sliceDeriv hA hb hC 0 K =
      F.deformationOperator hA hb K + P.valueDeriv hA hC (F.imaginaryForms.jetValue K) := by
    rw [valueDeriv_jetValue]
    simp [sliceDeriv]
  rw [h1, e]
  exact (congrArg (· + _) (MetricBundle.diracOperator_eq_add K)).trans ((add_assoc _ _ _).trans
    (MetricBundle.diracOperator_eq_add (B := fieldMulL T.volume _ h + P.valueDeriv hA hC) K).symm)

end FurtherProofs.Orbifold.Perturbation

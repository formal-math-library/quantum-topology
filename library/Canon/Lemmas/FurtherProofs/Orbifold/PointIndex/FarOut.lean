/-
The linearised equation over an orbifold at smooth forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.ValueDeriv

/-!
# The linearised equation at smooth forms over orbifolds

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.deformation_congr`: the deformation operator at a point
  depends on the one-form near the point.
* `FurtherProofs.Orbifold.Perturbation.toForm_sliceDeriv`: the linearised equation at smooth
  forms.
-/

open scoped Quaternion ENNReal NNReal Topology
open MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

/-- The deformation operator at a point depends on the connection at the point and on the one-form
near the point. -/
theorem QuaternionBundle.deformation_congr {B a b : M → FormSpace} {x : M} (h : A x = B x)
    (hab : a =ᶠ[𝓝 x] b) : F.deformation A a x = F.deformation B b x := by
  rw [deformation_eq, deformation_eq, h, hab.self_of_nhds]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ =>
    congrArg _ (MetricBundle.deriv_congr_of_eventuallyEq hab k))

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {P : Perturbation F} {C : ℝ≥0}

/-- **The linearised equation** at smooth forms. -/
theorem Perturbation.toForm_sliceDeriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {K : F.imaginaryForms.jets} {u : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K.1 u) : ∀ᵐ x ∂T.volume,
      toForm (P.sliceDeriv hA hb hC 0 K x) = F.deformation A (fun y => toForm (u y)) x +
        P.deriv A (fun y => toForm (u y)) x := by
  have h1 : P.sliceDeriv hA hb hC 0 K =
      F.deformationOperator hA hb K + P.valueDeriv hA hC (F.imaginaryForms.jetValue K) := by
    rw [valueDeriv_jetValue]
    simp [sliceDeriv]
  rw [h1]
  filter_upwards [Lp.coeFn_add (F.deformationOperator hA hb K)
    (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)),
    QuaternionBundle.toForm_deformationOperator hA hb hK, P.toForm_valueDeriv hA hC hK]
    with x h2 h3 h4
  rw [h2, Pi.add_apply, map_add, h3, h4]

end FurtherProofs.Orbifold

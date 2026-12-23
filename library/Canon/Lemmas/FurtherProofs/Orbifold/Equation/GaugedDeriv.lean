/-
The linearised equation with gauge fixing at connections of class `L²_1`, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap

/-!
# The linearised equation at rough connections

The linearised equation of anti-self-duality at a connection `B`, with the gauge fixing of `B`,
depends continuously on `B` in the norm of `L²_1`.  So it is defined at all connections of this
class.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.gaugedDeriv`: **the linearised equation.**

## Main results

* `FurtherProofs.Orbifold.Perturbation.toForm_gaugedDeriv`: the values at smooth forms.
* `FurtherProofs.Orbifold.Perturbation.continuous_gaugedDeriv`: continuity.
* `FurtherProofs.Orbifold.Perturbation.gaugedDeriv_eq_sliceDeriv`: smooth connections.
-/

open scoped NNReal
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryBracket toForm toForm_imaginaryBracket
  toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
  {w v : M → ImaginaryForm 4} {J K : F.imaginaryForms.jets} (P : Perturbation F) {C : ℝ≥0}
  (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)

/-- **The linearised equation with gauge fixing** at the connection `A + J`, for a form `J` of class
`L²_1`. -/
def gaugedDeriv (J : F.imaginaryForms.jets) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  F.deformationOperator hA hb + MetricBundle.jetProduct hC imaginaryBracket J + P.jetDeriv hA hC J

variable {P}

/-- The values at smooth forms. -/
theorem toForm_gaugedDeriv (hJ : F.imaginaryForms.IsJet J.1 w) (hK : F.imaginaryForms.IsJet K.1 v) :
    ∀ᵐ x ∂T.volume, toForm (P.gaugedDeriv hA hb hC J K x) =
      F.deformation (A + fun y => toForm (w y)) (fun y => toForm (v y)) x +
        P.deriv (A + fun y => toForm (w y)) (fun y => toForm (v y)) x := by
  set D := F.deformationOperator hA hb K
  set B := MetricBundle.jetProduct hC imaginaryBracket J K
  filter_upwards [Lp.coeFn_add (D + B) (P.jetDeriv hA hC J K), Lp.coeFn_add D B,
    QuaternionBundle.toForm_deformationOperator hA hb hK,
    MetricBundle.coeFn_jetProduct hC imaginaryBracket J K, toForm_jetDeriv hA hC hJ hK,
    hJ.fst_ae_eq, hK.fst_ae_eq] with x h1 h2 h3 h4 h5 h6 h7
  rw [show P.gaugedDeriv hA hb hC J K x = _ from h1, Pi.add_apply, h2, Pi.add_apply, map_add,
    map_add, h3, h4, h5, toForm_imaginaryBracket, show F.imaginaryForms.jetValue J x = w x from h6,
    show F.imaginaryForms.jetValue K x = v x from h7, QuaternionBundle.deformation_eq,
    QuaternionBundle.deformation_eq, Pi.add_apply, map_add, add_apply, add_assoc (∑ _, _)]

/-- **The linearised equation is continuous** in the connection. -/
theorem continuous_gaugedDeriv : Continuous (P.gaugedDeriv hA hb hC) :=
  (continuous_const.add (MetricBundle.jetProduct hC imaginaryBracket).continuous).add
    (LipschitzWith.of_dist_le_mul (K := P.jetBound C) fun J J' => by
      simpa only [dist_eq_norm] using norm_jetDeriv_sub_le hA hC J J').continuous

/-- **The linearised equation at smooth connections.** -/
theorem gaugedDeriv_eq_sliceDeriv (hJ : F.imaginaryForms.IsJet J.1 w) {A' : M → FormSpace}
    (hA' : F.IsConnection A') (hb' : ∃ K, ∀ x, ‖A' x‖ ≤ K) (e : ∀ x, A' x = A x + toForm (w x)) :
    P.gaugedDeriv hA hb hC J = P.sliceDeriv hA' hb' hC 0 := by
  have h0 : P.sliceDeriv hA' hb' hC 0 = P.gaugedDeriv hA' hb' hC 0 := by
    simp [sliceDeriv, gaugedDeriv]
  rw [h0]
  refine DFunLike.coe_injective (F.imaginaryForms.denseRange_smoothJet.equalizer
    (P.gaugedDeriv hA hb hC J).continuous (P.gaugedDeriv hA' hb' hC 0).continuous
      (funext fun v => Lp.ext ?_))
  have hv := MetricBundle.isJet_smoothJet v
  filter_upwards [toForm_gaugedDeriv (P := P) hA hb hC hJ hv,
    toForm_gaugedDeriv (P := P) hA' hb' hC (J := 0) .zero hv] with x h1 h2
  refine toForm.injective (h1.trans (Eq.trans ?_ h2.symm))
  have h3 : A + (fun y => toForm (w y)) = A' + fun y => toForm ((0 : M → ImaginaryForm 4) y) :=
    funext fun y => by simp [e]
  rw [h3]

end FurtherProofs.Orbifold.Perturbation

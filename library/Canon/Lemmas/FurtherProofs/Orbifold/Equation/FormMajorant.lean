/-
The averages of imaginary one-forms over an orbifold are finite almost everywhere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PerturbationMap

/-!
# The averages of one-forms over orbifolds

The terms of a perturbation are bounded by averages of the forms, given by its majorant.  For smooth
forms of class `L²` these are finite almost everywhere.

## Main result

* `FurtherProofs.Orbifold.Perturbation.ae_majorant_toForm_ne_top`
-/

open MeasureTheory
open scoped ENNReal
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The averages of a smooth form of class `L²` are finite almost everywhere. -/
theorem ae_majorant_toForm_ne_top (P : Perturbation F) {K : F.imaginaryForms.jets}
    {v : M → ImaginaryForm 4} (hK : F.imaginaryForms.IsJet K.1 v) :
    ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖toForm (v y)‖ₑ) x ≠ ⊤ := by
  refine ae_majorant_ne_top (QuaternionBundle.isConnection_toForm hK.isSmooth).1 ?_
  rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (v x)),
    ← eLpNorm_congr_ae hK.fst_ae_eq]
  exact Lp.eLpNorm_ne_top _

end FurtherProofs.Orbifold.Perturbation

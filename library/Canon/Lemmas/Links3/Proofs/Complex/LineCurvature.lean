import Canon.Lemmas.Links3.Complex.ConjugateDerivative
import Canon.Lemmas.Links3.Complex.DDbar
import Canon.Lemmas.Links3.Proofs.Complex.LineFields
import Canon.Lemmas.Links3.Proofs.Complex.PotentialForm
import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Published3.Complex.ChernCurvature

/-!
# The curvature of a line field

The curvature of a line field in the proof of the Hodge-Riemann relations is the real form
`dd^c log ‖v‖²` of the vectors in the charts.  The curvature of the Chern connection of the
Hermitian line bundle is `i / 2` times this form.

## Main result

* `Published3.Links.LineFields.curvature_bundle`: the official curvature is `i / 2` times the form.
-/

open Complex HodgeRiemann
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.LineFields

open GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- The second derivative of a real function with complex values. -/
theorem fderiv_fderiv_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    (h : ContDiff ℝ 2 φ) (z u v : E) :
    fderiv ℝ (fderiv ℝ fun w => (φ w : ℂ)) z u v = (fderiv ℝ (fderiv ℝ φ) z u v : ℂ) := by
  have h1 : fderiv ℝ (fun w => (φ w : ℂ)) = fun y => ofRealCLM ∘L fderiv ℝ φ y := funext fun y =>
    (ofRealCLM.hasFDerivAt.comp y (h.differentiable two_ne_zero y).hasFDerivAt).fderiv
  have h2 := ((h.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z).hasFDerivAt
  rw [h1]
  exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℂ => A u v)
    ((ContinuousLinearMap.compL ℝ E ℝ ℂ ofRealCLM).hasFDerivAt.comp z h2).fderiv

/-- **The curvature of a line field.**  The curvature of the Chern connection of its Hermitian line
bundle is `i / 2` times the form on the glued space which has in every chart the coefficients of the
curvature of the line field. -/
theorem curvature_bundle (L : X.LineField F) (x : Space X) :
    HermitianLineBundle.curvature (bundle L) x =
      (I / 2) • ofRealCLM.compContinuousAlternatingMap (form L.curvature 2 x) := by
  have hφ : ContDiff ℝ 2 (L.logNormSq (index x)) :=
    (L.contDiff_logNormSq _).of_le (WithTop.coe_le_coe.mpr le_top)
  let f (y : Space X) : ℂ := L.logNormSq (index x) (chart X (index x) y)
  have hf : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) 2 f x :=
    (ofRealCLM.contDiff.comp hφ).contDiffAt.contMDiffAt.comp x contMDiffAt_extChartAt
  have h1 : f ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm = fun z => (L.logNormSq (index x) z : ℂ) :=
    funext fun z => congrArg (fun w => (L.logNormSq (index x) w : ℂ)) chart_param
  refine ContinuousAlternatingMap.ext_fin_two (E := Fin d → ℂ) fun u v => ?_
  have h2 := extDeriv_dolbeault_functionForm hf u v
  have hx : extChartAt 𝓘(ℝ, Fin d → ℂ) x x = chart X (index x) x := rfl
  rw [h1, hx, fderiv_fderiv_ofReal hφ, fderiv_fderiv_ofReal hφ] at h2
  have h3 : form L.curvature 2 x ![u, v] = _ :=
    (congrArg (fun η : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
      (PotentialForm.alternating_ddForm _ _)).trans
        (ComplexForm.extDeriv_dc_apply hφ.contDiffAt u v)
  refine (congrArg Neg.neg h2).trans
    (Eq.trans ?_ (congrArg (fun t : ℝ => I / 2 * (t : ℂ)) h3).symm)
  push_cast
  ring

end Published3.Links.LineFields

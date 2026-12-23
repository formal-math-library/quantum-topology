/-
Connections and tensor valued forms on a complex vector space.
-/
import Canon.Manifold.AtiyahClass
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.RozanskyWitten.AlternatingForms

/-!
# Connections and tensor valued forms on a vector space

A complex vector space is a complex manifold with one chart, the identity.  There a family of
Christoffel symbols is a connection exactly when it is smooth, and a form with values in covariant
tensors is its own expression in the chart.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.HolomorphicConnection

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}

/-- The Christoffel symbols on a vector space in the only chart. -/
theorem christoffelInChart_vectorSpace (Γ : E → E →L[ℂ] E →L[ℂ] E) (x : E) :
    christoffelInChart Γ x = Γ := by
  funext z
  have h : fderiv ℂ (fderiv ℂ (id : E → E)) z = 0 := by
    have h' : fderiv ℂ (id : E → E) = fun _ => ContinuousLinearMap.id ℂ E := funext fun _ => fderiv_id
    rw [h', (hasFDerivAt_const (ContinuousLinearMap.id ℂ E) z).fderiv]
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp [christoffelInChart, chartAt_self_eq, h]

/-- Smooth symbols on a vector space are a connection, and no others. -/
theorem isConnectionOneZero_iff_contDiff {Γ : E → E →L[ℂ] E →L[ℂ] E} :
    IsConnectionOneZero Γ ↔ ContDiff ℝ ∞ Γ := by
  simp [IsConnectionOneZero, christoffelInChart_vectorSpace, chartAt_self_eq, contDiffOn_univ]

/-- The curvature on a vector space: the conjugate linear part of the derivative of the symbols. -/
theorem atiyahForm_vectorSpace (Γ : E → E →L[ℂ] E →L[ℂ] E) (z : E) :
    atiyahForm Γ z = ContinuousAlternatingMap.ofSubsingleton ℝ E (E →L[ℂ] E →L[ℂ] E) (0 : Fin 1)
      (conjLinearPart (fderiv ℝ Γ z)) := by
  refine Eq.trans ?_ (antilinearPart_ofSubsingleton (fderiv ℝ Γ z))
  change antilinearPart (ContinuousAlternatingMap.ofSubsingleton ℝ E _ (0 : Fin 1)
    (fderiv ℝ (christoffelInChart Γ z) (extChartAt 𝓘(ℂ, E) z z))) = _
  rw [christoffelInChart_vectorSpace]
  simp [chartAt_self_eq]

/-- A tensor valued form on a vector space in the only chart. -/
theorem tensorFormInChart_vectorSpace (Φ : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r) (x : E) :
    tensorFormInChart (X := E) x Φ = Φ := by
  funext z
  refine ContinuousAlternatingMap.ext fun u => ContinuousMultilinearMap.ext fun v => ?_
  simp [tensorFormInChart, chartAt_self_eq,
    formInChart_modelSpace 𝓘(ℝ, E) x Φ]

/-- The smooth tensor valued forms of type `(0, q)` on a vector space. -/
theorem isSmoothTensorForm_iff_contDiff {Φ : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r} :
    IsSmoothTensorForm (X := E) Φ ↔ (∀ x, IsAntilinearForm (Φ x)) ∧ ContDiff ℝ ∞ Φ := by
  simp only [IsSmoothTensorForm, tensorFormInChart_vectorSpace, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target, contDiffOn_univ, forall_const]

end Published2.HolomorphicConnection

end

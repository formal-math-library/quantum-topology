/-
The convergence of the integrals in the corrected series of a knot.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Lemmas.Jacobi.Invariance.BlockWeight
import Canon.Lemmas.Jacobi.Invariance.FaceValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The convergence of the integrals in the corrected series

The integrals of the diagrams without small loop on a knot converge absolutely, with any
directions of the edges, and their products with the classes do not see the orientations of the
vertices.  Those on the lines converge absolutely, as they do on the face where all the vertices
run together.

## Main results

* `Jacobi.Invariance.knotConfiguration_clauses`
* `Jacobi.Invariance.anomaly_clause`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace Jacobi.Invariance

open Convergence renaming Space → Vec

variable {t s : ℕ}

/-- On a knot the integrals converge absolutely, do not depend on the directions of the edges,
and their products with the classes do not depend on the orientations of the vertices. -/
theorem knotConfiguration_clauses (K : Knot.Link 𝓘(ℝ, Vec) Vec 1)
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) :
    (∀ T : Finset (HalfEdge (Fin t) (Fin s)), D.IsEdgeDirection T →
      IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) ∧
      ∫ c in D.knotConfigurationDomain (K 0), D.knotConfigurationDensity T (K 0) c =
        D.knotConfigurationIntegral (K 0)) ∧
    ∀ v : Fin t,
      (D.reverseVertex v).knotConfigurationIntegral (K 0) • (D.reverseVertex v).closedClass ℝ =
        D.knotConfigurationIntegral (K 0) • D.closedClass ℝ := by
  refine ⟨fun T hT => ⟨?_, knotConfigurationIntegral_eq D hT _⟩, fun v =>
    knotConfigurationIntegral_smul_closedClass_reverseVertex D v _⟩
  refine Convergence.integrableOn_density (contMDiff_iff_contDiff.1 (K.contMDiff' 0))
    (K.periodic 0) (fun u hu => K.mfderiv_ne_zero' 0 u ?_)
    (fun u v h => (K.injective' 0 0 u v h).2) D hD hT
  rw [mfderiv_eq_fderiv]
  exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, hu]; rfl)

/-- The integrals of the diagrams on the lines converge absolutely. -/
theorem anomaly_clause {m : ℕ} (D : Diagram (Fin t) (Fin (m + 2))) (hD : D.IsLoopFree) :
    IntegrableOn D.anomalyDensity D.anomalyDomain :=
  integrableOn_anomalyDensity D (isEdgeDirection_edgeTails D) fun Γ u₀ V =>
    integrableOn_increasingScreens ((anomalousFace t m).integrableOn_window V hD _
      (isGauge_anomalousGauge _) (isSectorWeight_cyclicWeight Γ u₀ t (m + 2))
      ((anomalousFace t m).hasWeight_cyclicFaceWeight _))

end Jacobi.Invariance

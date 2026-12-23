/-
The operators between the linearised equation and `∂̄ + ∂̄*` on slow paths over a bifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DolbeaultEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultSlice

/-!
# The operators between the linearised equation and `∂̄ + ∂̄*`

The operators which join the linearised equation along a path of connections over a closed
three-dimensional bifold to `∂̄_B + ∂̄_B*` are on the slow paths of smooth pairs the derivative in
time and operators of the slices.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldSlice.isPathOperator_dolbeaultHomotopy`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module InstantonWeb GaugeAnalysis
open FarTopology.Excision (OrbifoldField dolbeaultHomotopy homotopyHessian pathOperator
  restrictToCharts timeDerivative)
open GaugeAnalysis.TwistedOrientation (restrictToCharts_smul)
open FurtherProofs.InstantonKnot (IsPathOperator)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {S : SliceTerm N.quaternions}
  {w : Set N.Space} {π : InstantonWeb.Perturbation N.atlas univ w}
  {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}

/-- **The operators which join the linearised equation to `∂̄ + ∂̄*`** on slow paths of smooth
pairs. -/
theorem isPathOperator_dolbeaultHomotopy
    (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
    {C : ℝ → FrameOneForm N.atlas} (hC : ∀ t, N.bundle.IsConnection (C t)) (s χ : ℝ → ℝ)
    (T : End ℝ (SmoothSection N.quaternions.imaginaryPairs)) :
    IsPathOperator T (fun t => (1 - s t) • S.hessian (isConnection_toForm N.metric N.isOriented
        N.convex_domain N.isConnection (isOneForm_sub (hC t) N.isConnection)) +
      s t • ((1 - χ t) • complexHomotopy (fieldStructure ξ S) (S.hessian (isConnection_toForm
        N.metric N.isOriented N.convex_domain N.isConnection
          (isOneForm_sub (hC t) N.isConnection))) 1 + χ t • dolbeaultHessian ξ S (hC t)) + T)
      (orientingPath N.metric N.isOriented N.convex_domain N.isConnection)
      (dolbeaultHomotopy ξ π L C s χ) := by
  let φ : SmoothSection N.quaternions.imaginaryPairs →ₗ[ℝ] FramePair N.atlas :=
    (pairForms N.bundle).subtype ∘ₗ
      (pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm.toLinearMap
  let D (t : ℝ) := S.hessian (isConnection_toForm N.metric N.isOriented N.convex_domain
    N.isConnection (isOneForm_sub (hC t) N.isConnection))
  let E (t : ℝ) (v : FramePair N.atlas) : FramePair N.atlas :=
    (1 - s t) • homotopyHessian ξ π L 0 (C t) v + s t • ((1 - χ t) •
      homotopyHessian ξ π L 1 (C t) v + χ t • Dolbeault.sliceOperator N.metric ξ.toFun (C t) v)
  have h1 (t) (v) (r : ℝ) : restrictToCharts (homotopyHessian ξ π L r (C t) (φ v)) =
      φ (complexHomotopy (fieldStructure ξ S) (D t) r v) :=
    restrictToCharts_homotopyHessian ξ hS (hC t) r v
  have h2 (t) (v) : restrictToCharts (Dolbeault.sliceOperator N.metric ξ.toFun (C t) (φ v)) =
      φ (dolbeaultHessian ξ S (hC t) v) := restrictToCharts_sliceOperator ξ S (hC t) v
  let G (t : ℝ) : End ℝ (SmoothSection N.quaternions.imaginaryPairs) := (1 - s t) • D t +
    s t • ((1 - χ t) • complexHomotopy (fieldStructure ξ S) (D t) 1 +
      χ t • dolbeaultHessian ξ S (hC t))
  have h3 (v) : ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm v).1 =
      φ v := rfl
  have hE (t) (v) : restrictToCharts (E t ((pairEquiv N.metric N.isOriented N.convex_domain
      N.isConnection).symm v).1) = ((pairEquiv N.metric N.isOriented N.convex_domain
        N.isConnection).symm (G t v)).1 := by
    rw [h3, h3]
    simp only [E, restrictToCharts_add, restrictToCharts_smul, h1, h2, ← map_smul, ← map_add]
    simp [G, complexHomotopy]
  have h4 : IsPathOperator T (fun t => G t + T)
      (orientingPath N.metric N.isOriented N.convex_domain N.isConnection) fun u t =>
        restrictToCharts (timeDerivative u t + E t (u t)) := by
    clear_value E G
    exact isPathOperator_timeDerivative_add hE T
  refine fun u v hs => Eq.trans (funext fun t => ?_) (h4 u v hs)
  rw [dolbeaultHomotopy, restrictToCharts_cylinderOperator ξ u.2]
  simp only [pathOperator, ← restrictToCharts_smul, ← restrictToCharts_add]
  congr 1
  module

end FurtherProofs.Orbifold.Official.BifoldSlice

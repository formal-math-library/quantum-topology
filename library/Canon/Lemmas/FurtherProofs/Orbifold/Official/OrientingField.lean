/-
The complex structure of a unit vector field of a bifold, and the operators which orient critical
connections on slow paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairQuaternion
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms

/-!
# The operators which orient critical connections

The signs of trajectories over a closed bifold use the complex structure of a unit vector field.  On
the smooth pairs over the orbifold it is the complex structure of a smooth one-form of length one.
The operators of paths of connections are on the slow paths of smooth pairs the derivative in time
and the extended Hessians, which are moved to their complex linear parts.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldSlice.unitForm`: the one-form of the field.
* `FurtherProofs.Orbifold.Official.BifoldSlice.fieldStructure`: its complex structure.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldSlice.symm_fieldStructure`: the complex structure on
  pairs of forms.
* `FurtherProofs.Orbifold.Official.BifoldSlice.isPathOperator_pathOperator`: the operators.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module InstantonWeb GaugeAnalysis
open FarTopology.Excision (OrbifoldField homotopyHessian pathOperator restrictToCharts)
open GaugeAnalysis.TwistedOrientation (pairI_mem_pairForms pairI_restrictToCharts restrictToCharts_smul
  restrictToCharts_sub)
open FurtherProofs.InstantonKnot (IsPathOperator coe_pairProduct pairProduct_neg)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) (S : SliceTerm N.quaternions)

private theorem exists_unitForm : ∃ v : (N.datum S).UnitForm,
    (v.toFun = fun p : N.Slice => -WithLp.toLp 2 (fieldValue N.convex_domain ξ p)) ∧
    ∃ hv : v.IsSmooth, ∀ u : SmoothSection N.quaternions.imaginaryPairs,
      ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm
        (hv.isComplexField.sections u)).1 =
          ξ.pairI ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm u).1 := by
  have h1 : (MetricBundle.trivial (N.datum S).frame ℝ).forms.IsSmooth fun p : N.Slice =>
      -WithLp.toLp 2 (fieldValue N.convex_domain ξ p) :=
    (isSmooth_fieldValue N.isOriented N.convex_domain ξ).neg
  obtain ⟨v, hv⟩ := SliceDatum.exists_unitForm_of_isSmooth h1 fun p => by
    refine (norm_neg _).trans ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    rw [PiLp.norm_sq_eq_of_L2, one_pow]
    simpa using sum_fieldValue_sq N.convex_domain ξ p
  refine ⟨v, hv, (congrArg (MetricBundle.trivial (N.datum S).frame ℝ).forms.IsSmooth hv).mpr h1,
    fun u => ?_⟩
  obtain ⟨u, rfl⟩ :=
    (pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).surjective u
  rw [LinearEquiv.symm_apply_apply]
  refine congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 (DFunLike.ext _ _ fun p =>
    Subtype.ext ?_) : _ = (⟨ξ.pairI u.1, pairI_mem_pairForms ξ N.isOriented u.2⟩ :
      pairForms N.bundle))
  have h2 := pairProduct_neg (WithLp.toLp 2 (fieldValue N.convex_domain ξ p))
    (toPair N.metric N.convex_domain u.1 p)
  rw [← congrFun hv p, eq_comm, neg_eq_iff_eq_neg] at h2
  exact (congrArg Subtype.val h2.symm).trans ((coe_pairProduct _ _).trans
    (toPair_pairI N.convex_domain ξ u.1 p).symm)

/-- The one-form of length one of a unit vector field, up to the sign. -/
def unitForm : (N.datum S).UnitForm := (exists_unitForm ξ S).choose

/-- The one-form in terms of the components of the field. -/
theorem toFun_unitForm (p : N.Slice) :
    (unitForm ξ S).toFun p = -WithLp.toLp 2 (fieldValue N.convex_domain ξ p) :=
  congrFun (exists_unitForm ξ S).choose_spec.1 p

theorem isSmooth_unitForm : (unitForm ξ S).IsSmooth := (exists_unitForm ξ S).choose_spec.2.choose

/-- The complex structure of a unit vector field on smooth pairs. -/
def fieldStructure : End ℝ (SmoothSection N.quaternions.imaginaryPairs) :=
  (isSmooth_unitForm ξ S).isComplexField.sections.toLinearMap

/-- **The complex structure of the field** on pairs of forms. -/
theorem symm_fieldStructure (u : SmoothSection N.quaternions.imaginaryPairs) :
    ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm
      (fieldStructure ξ S u)).1 =
        ξ.pairI ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm u).1 :=
  (exists_unitForm ξ S).choose_spec.2.choose_spec u

variable {w : Set N.Space} {π : InstantonWeb.Perturbation N.atlas univ w}
  {L : SpinLift N.bundle (univ \ (N.singular ∪ w))} {S}

variable (N) in
/-- The pair of forms of a smooth pair. -/
private def pair : SmoothSection N.quaternions.imaginaryPairs →ₗ[ℝ] FramePair N.atlas :=
  (pairForms N.bundle).subtype ∘ₗ
    (pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm.toLinearMap

/-- The moved extended Hessian on pairs of forms. -/
theorem restrictToCharts_homotopyHessian
    (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
    {C : FrameOneForm N.atlas} (hC : N.bundle.IsConnection C) (s : ℝ)
    (v : SmoothSection N.quaternions.imaginaryPairs) :
    restrictToCharts (homotopyHessian ξ π L s C
      ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm v).1) =
        ((pairEquiv N.metric N.isOriented N.convex_domain N.isConnection).symm
          (complexHomotopy (fieldStructure ξ S) (S.hessian (isConnection_toForm N.metric
            N.isOriented N.convex_domain N.isConnection (isOneForm_sub hC N.isConnection)))
              s v)).1 := by
  change restrictToCharts (homotopyHessian ξ π L s C (N.pair v)) = N.pair _
  set D := S.hessian (isConnection_toForm N.metric N.isOriented N.convex_domain N.isConnection
    (isOneForm_sub hC N.isConnection))
  have h1 (v : SmoothSection N.quaternions.imaginaryPairs) :
      restrictToCharts (extendedHessian N.metric π L C (N.pair v)) = N.pair (D v) :=
    restrictToCharts_extendedHessian N.metric N.isOriented N.convex_domain N.isConnection hS hC v
  have h2 (v : SmoothSection N.quaternions.imaginaryPairs) :
      N.pair (fieldStructure ξ S v) = ξ.pairI (N.pair v) := symm_fieldStructure ξ S v
  rw [homotopyHessian, restrictToCharts_sub, restrictToCharts_smul, restrictToCharts_smul,
    ← pairI_restrictToCharts, ← h2, h1, h1, ← h2, ← map_smul N.pair, ← map_smul N.pair,
    ← map_sub]
  rfl

/-- **The operator of a path of connections** on slow paths of smooth pairs. -/
theorem isPathOperator_pathOperator
    (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
    {C : ℝ → FrameOneForm N.atlas} (hC : ∀ t, N.bundle.IsConnection (C t)) (s : ℝ → ℝ)
    (T : End ℝ (SmoothSection N.quaternions.imaginaryPairs)) :
    IsPathOperator T (fun t => complexHomotopy (fieldStructure ξ S) (S.hessian
        (isConnection_toForm N.metric N.isOriented N.convex_domain N.isConnection
          (isOneForm_sub (hC t) N.isConnection))) (s t) + T)
      (orientingPath N.metric N.isOriented N.convex_domain N.isConnection)
      (pathOperator ξ π L C s) :=
  isPathOperator_timeDerivative_add
    (fun t => restrictToCharts_homotopyHessian ξ hS (hC t) (s t)) T

end FurtherProofs.Orbifold.Official.BifoldSlice

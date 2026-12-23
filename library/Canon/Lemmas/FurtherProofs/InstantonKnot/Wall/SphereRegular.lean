/-
Regular anti-self-dual connections over the products of a sphere and a torus of smaller area.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.ProductStretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.OddTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallDimension

/-!
# Regular connections over the products of a sphere and a torus

If the area of the round sphere is larger than that of the torus, then the anti-self-dual
connections on the bundle of the wall are irreducible.  Since the curvature of the sphere is
positive they are regular, and their dimension is four.

## Main results

* `FurtherProofs.InstantonKnot.wallMetric_eq_prod`: the metric is a product.
* `FurtherProofs.InstantonKnot.exists_hasGap_and_isRegularPoint`: the connections are regular.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A multiple of the metric of the second factor. -/
theorem wallStretch_eq_prod (r : ℝ) : wallStretch r =
    ((1 : roundSphere.Stretch).prod (squareTorus.homothety r) : wallFrame.Stretch) := by
  refine MetricFrame.Stretch.ext (funext fun x => ?_)
  show Matrix.diagonal ![1, 1, exp r, exp r] = productTurn (m := 2) (n := 2) 1 (exp r • 1)
  rw [productTurn, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_one, Matrix.fromBlocks_diagonal,
    Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- **The metrics near the wall** are the products of the round sphere and square tori. -/
theorem wallMetric_eq_prod (r : ℝ) :
    wallMetric r = roundSphere.prod (squareTorus.stretch (squareTorus.homothety r)) := by
  rw [wallMetric, wallStretch_eq_prod]
  refine (MetricFrame.stretch_prod _ _).trans ?_
  rw [MetricFrame.stretch_one]

/-- The product of the round sphere and a flat torus. -/
theorem hasPlaneFactor_wallMetric (r : ℝ) : (wallMetric r).HasPlaneFactor fun _ => 4 :=
  MetricFrame.isSurfaceTimesPlane_iff.1 (isSurfaceTimesPlane_wallMetric r)

/-- **Regular connections** over the product of the round sphere and a smaller torus. -/
theorem exists_hasGap_and_isRegularPoint {r : ℝ} (hr : 0 < r)
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) :
    (∃ C, (wallLine r).toQuaternionBundle.HasGap A C) ∧
      (0 : Perturbation (wallLine r).toQuaternionBundle).IsRegularPoint 4 A := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have h := (hasPlaneFactor_wallMetric r).isIrreducible_of_sides
    (congrArg MetricFrame.frame (wallMetric_eq_prod r)) (hasSides_homothety r) hA
    (fun _ => isOddTorus_wallLine) (by
      rw [integral_chargeDensity_wallLine (wallLine r).toQuaternionBundle.isConnection_zero,
        volume_roundSphere, div_mul_div_comm, mul_self_sqrt pi_pos.le, mul_comm]
      exact mul_lt_mul_of_pos_left (div_lt_self pi_pos (by nlinarith [one_lt_exp_iff.2 hr]))
        (by positivity))
  refine ⟨hA.isConnection.exists_hasGap fun f hf h0 => h f hf.isSmooth hf.re_eq_zero h0,
    QuaternionBundle.isRegularPoint_of_surjective ?_
      ((hasPlaneFactor_wallMetric r).surjective_deformationOperator (fun _ => zero_le_four)
        ⟨Classical.arbitrary _, four_pos⟩ hA h)⟩
  have h1 := ((0 : Perturbation (wallLine r).toQuaternionBundle).family Unit).hasDimension_index
    (l := ()) (fun _ => Matrix.PosDef.one) hA.isConnection
    (wallLine r).toQuaternionBundle.isConnection_zero ⟨0, fun _ => norm_zero.le⟩
  rwa [index_wallLine hr.le, Module.finrank_zero_of_subsingleton] at h1

end FurtherProofs.InstantonKnot

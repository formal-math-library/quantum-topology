/-
The metrics and vector fields of the vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeBalls
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeDirected
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeVertexMetric

/-!
# Metrics and vector fields at the vertices of a cube of resolutions

Each link of a cube of resolutions, with the Hopf link in the ball far away, has an orbifold metric
and a vector field that is tangent to it and points along the link.

## Main definitions and results

* `CubeGeometry.metric`: the metric of a vertex.
* `CubeGeometry.metric_eq`: the metrics agree outside the balls of the crossings.
* `CubeGeometry.field`: the vector field of a vertex.
* `CubeGeometry.isDirectedAlong_field`: it points along the link.
-/

open Set SingularInstanton Metric Diagram Matrix
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)

/-- The metric of a vertex of the cube. -/
def metric (v : P.Crossing → ZMod 3) : Gram := G.tubes.spaceMetric (edgeTime v v 0)

/-- Outside the balls in which two vertices differ their metrics are the same. -/
theorem metric_eq {v u : P.Crossing → ZMod 3} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : x ∉ crossingBalls G.chart {i | v i ≠ u i}) : G.metric v x = G.metric u x := by
  rw [metric, metric, TubeSystem.spaceMetric, TubeSystem.spaceMetric,
    (G.agreeAt_of_notMem hx (fun i hi => ?_) h).metric_eq]
  rw [edgeTime, edgeTime, if_pos rfl, if_pos rfl, not_not.1 hi]

variable {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2)

/-- **The metric of a vertex is an orbifold metric** along the link with the Hopf link. -/
theorem isOrbifoldMetric_metric : IsOrbifoldMetric (G.ball hv).arcLink (G.metric v) :=
  TubeSystem.isOrbifoldMetric (G.rate_eq_zero v)
    (fun x hx => (G.exists_link_eq_iff hv x).trans ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    fun j => G.exists_extension j _

/-- The vector field of a vertex of the cube. -/
private theorem exists_field : ∃ J : TangentField (G.ball hv).arcLink.link,
    ∀ x, ‖x‖ = 1 → (fun a => J.toFun a x) = G.tubes.unitVector (edgeTime v v 0) x := by
  refine TubeSystem.exists_tangentField (G.rate_eq_zero v) fun i t => ?_
  exact ((G.exists_link_eq_iff hv _).1 ⟨i, t, rfl⟩).2

/-- The vector field of a vertex of the cube. -/
def field : TangentField (G.ball hv).arcLink.link := (G.exists_field hv).choose

/-- The components of the vector field. -/
theorem toFun_field {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (fun a => (G.field hv).toFun a x) = G.tubes.unitVector (edgeTime v v 0) x :=
  (G.exists_field hv).choose_spec x hx

/-- **The vector field points along the link.** -/
theorem isDirectedAlong_field : IsDirectedAlong (G.field hv).vector (G.link v).toSphere := by
  intro k s
  have h1 : DifferentiableAt ℝ (G.link v k) s :=
    ((G.link v).contMDiff k).contDiff.differentiable (by simp) s
  obtain ⟨a, ha, h2⟩ := G.isPlaneModel.directed v hv (G.link v) (G.carrier_eq v) k s
    (G.isDirectedAt v hv k s)
  obtain ⟨r, hr, h3⟩ := TubeSystem.exists_mulVec_deriv_eq (j := none) (G.rate_eq_zero v) h1
    (G.zeta_link_eq_zero hv k) ha (by rw [G.curve_eq]; exact h2)
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  have h4 : ‖G.link v k s‖ < G.tubes.radius + 1 := by
    by_contra h5
    have h6 := (G.tubes.far (G.link v k s) (by linarith)).2 none (edgeTime v v 0)
    rw [G.zeta_link_eq_zero hv, norm_zero, zero_pow two_ne_zero] at h6
    exact h6.not_gt G.tubes.size_pos
  set x := toQuaternion ((G.link v).toSphere k s)
  have hx : ‖x‖ = 1 := (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Subtype.prop _))
  have h5 : toQuaternion (deriv (fun s => ((G.link v).toSphere k s : EuclideanSpace ℝ (Fin 4))) s) =
      ∑ a, (r • G.tubes.unitVector (edgeTime v v 0) x) a • (x * imUnit a) := by
    have h6 : HasDerivAt (fun s => ((G.link v).toSphere k s : EuclideanSpace ℝ (Fin 4))) _ s :=
      ((Knot.contDiff_coe_stereoInv.differentiable (by simp) (G.link v k s)).hasFDerivAt
        |>.comp_hasDerivAt s h1.hasDerivAt)
    rw [h6.deriv, ← show _ = r • G.tubes.unitVector (edgeTime v v 0) x from h3]
    refine Eq.trans ?_ (fderiv_stereoInv h4 (deriv (G.link v k) s))
    exact (DFunLike.congr_fun
      (ContinuousLinearEquiv.comp_fderiv
        (f := fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (x := G.link v k s)
        Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv)
      (deriv (G.link v k) s)).symm
  rw [h5, TangentField.vector, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hr.ne',
    ← congrFun (G.toFun_field hv hx) a]

end FurtherProofs.SingularCube.CubeGeometry

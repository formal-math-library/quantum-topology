/-
The frame of the three-sphere as a pure gauge connection.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.InstantonFloer.Closed.SphereModel
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# A gauge image of the trivial connection which is not zero

In the quaternion frame of the three-sphere the connection `(i, j, k)` is `g⁻¹ dg` for the gauge
transformation `g p = p`.  So the orbit of the trivial connection is more than the zero form.

* `GaugeAnalysis.exists_gaugeTransform_eq_frameForm`: the connection and its gauge transformation.
* `GaugeAnalysis.exists_gaugeTransform_zero_ne_zero`: the orbit of zero has another point.
-/

open scoped Manifold ContDiff Quaternion
open Set
open InstantonFloer.Closed
open SingularInstanton (imUnit)

noncomputable section

namespace GaugeAnalysis

/-- It is the transform of the trivial connection by the identity of the three-sphere, read as a
map to the unit quaternions. -/
theorem exists_gaugeTransform_eq_frameForm :
    ∃ g ∈ gaugeGroup Manifold.RoundThree, gaugeTransform sphereModel g 0 = fun a _ => imUnit a := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun p => L (p : EuclideanSpace ℝ (Fin 4)), ⟨L.contDiff.comp_contMDiff
    contMDiff_coe_sphere, fun p => (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans
      (norm_eq_of_mem_sphere p)⟩, ?_⟩
  funext a p
  have hne : L (p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
    have hn := (Quaternion.linearIsometryEquivTuple.symm.norm_map
      (p : EuclideanSpace ℝ (Fin 4))).trans (norm_eq_of_mem_sphere p)
    rw [show Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4)) = 0 from h,
      norm_zero] at hn
    norm_num at hn
  have hd : sphereModel.deriv a (fun q => L (q : EuclideanSpace ℝ (Fin 4))) p =
      L (p : EuclideanSpace ℝ (Fin 4)) * imUnit a := by
    rw [OrientedFrame.deriv, Manifold.frameDeriv_clm_apply sphereModel.toFun a _
      ((contMDiff_coe_sphere p).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))]
    change L (mvfderiv (𝓡 3) Subtype.val p (Manifold.quatFrame p (EuclideanSpace.single a 1))) = _
    rw [Manifold.mvfderiv_coe_quatFrame]
    have hv : ∀ v : EuclideanSpace ℝ (Fin 4),
        (L v).re = v 0 ∧ (L v).imI = v 1 ∧ (L v).imJ = v 2 ∧ (L v).imK = v 3 := fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩
    ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        hv] <;>
      fin_cases a <;>
      simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one,
        Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]
  simp [gaugeTransform, hd, inv_mul_cancel_left₀ hne]

/-- So some gauge image of the trivial connection of the three-sphere is not zero. -/
theorem exists_gaugeTransform_zero_ne_zero :
    ∃ g ∈ gaugeGroup Manifold.RoundThree, gaugeTransform sphereModel g 0 ≠ 0 := by
  obtain ⟨g, hg, h⟩ := exists_gaugeTransform_eq_frameForm
  refine ⟨g, hg, fun h0 => ?_⟩
  have := congrArg QuaternionAlgebra.imI (congrFun (congrFun (h.symm.trans h0) 0)
    ⟨EuclideanSpace.single 0 1, by simp⟩)
  simp [imUnit_imI] at this

end GaugeAnalysis

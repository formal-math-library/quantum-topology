/-
The orientation of the 3-sphere as an orbifold.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Branched
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ConeSphere
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap

/-!
# The orientation of the 3-sphere as an orbifold

The frames of the 3-sphere with cone angle `π` along the zeros of a function belong to the
orientation of the sphere, if they are positive over a dense set.

## Main results

* `FurtherProofs.Orbifold.exists_preserves_coneSphere`: the orientation.
* `FurtherProofs.Orbifold.MetricFrame.isOver_coneSphere`: the frames.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Metric SingularInstanton Function Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable (ζ : SimpleFunction)

/-- The sphere has the orientation of the unit sphere of `ℝ⁴`. -/
theorem exists_preserves_coneSphere : ∃ o : Manifold.Orientation (𝓡 3) (ConeSphere ζ),
    o.Preserves (sphereOrientation 3) (coneSphereDiffeomorph ζ) := by
  obtain ⟨o, ho⟩ := exists_preservesAt_of_isSimpleRoot (sphereOrientation 3)
    ((coneSphereDiffeomorph ζ).contMDiff.of_le (by simp)) dense_univ
    (fun y _ => ((coneSphereDiffeomorph ζ).mfderivToContinuousLinearEquiv (by simp) y).injective)
    fun x hx => absurd (mem_univ x) hx
  exact ⟨o, fun y => ho y (mem_univ y)⟩

/-- The left-invariant frame of the 3-sphere is positive. -/
theorem frameSign_quatFrame (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : frameSign ((sphereOrientation 3).toFun p)
      (fun i => quatFrame p (EuclideanSpace.single (Fin.cast h i) 1)) = 1 := by
  let b := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr h.symm)).map (quatFrame p)
  have h1 : b.orientation = (sphereOrientation 3).toFun p := by
    rw [← quatFrame_orientation, Basis.orientation_map, Basis.orientation_reindex]
    rfl
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (frameSign_basis_of_eq h1)
  simp [b]

namespace DoubleCover

variable {ζ} {y : DoubleCover ζ}

/-- The differential of the projection to the sphere. -/
private def pointDeriv (y : DoubleCover ζ) : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) point y

private theorem pointDeriv_tangent {c : Fin 3 → ℝ} {z : ℂ} (h : IsTangent y c z) :
    pointDeriv y (tangent y c z) = ∑ a, c a • (y.point * imUnit a) := mfderiv_point_tangent h

private theorem sum_inner_pointDeriv (X : TangentSpace (𝓡 3) y) :
    ∑ a, ⟪pointDeriv y X, y.point * imUnit a⟫ • (y.point * imUnit a) = pointDeriv y X := by
  obtain ⟨c, z, hc, rfl⟩ := exists_eq_tangent X
  rw [pointDeriv_tangent hc]
  exact sum_inner_smul_mul_imUnit y.norm_point (inner_self_sum_smul_mul_imUnit _ _)

private theorem injective_pointDeriv (hy : y.root ≠ 0) : Injective (pointDeriv y) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX => ?_
  obtain ⟨c, z, hc, rfl⟩ := exists_eq_tangent X
  rw [pointDeriv_tangent hc] at hX
  have h1 : c = 0 := funext fun a => by
    rw [← inner_sum_smul_mul_imUnit y.norm_point c a, hX, inner_zero_left, Pi.zero_apply]
  refine (tangent_eq_zero_iff hc).2 ⟨h1, ?_⟩
  have h2 : 2 * y.root * z = 0 := by rw [hc, h1]; simp
  exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hy)

/-- The components of tangent vectors in the left-invariant frame of the 3-sphere. -/
private def components (X : Fin 3 → TangentSpace (𝓡 3) y) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i a => ⟪pointDeriv y (X i), y.point * imUnit a⟫

private theorem components_sum (R : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → TangentSpace (𝓡 3) y) :
    components (fun i => ∑ j, R i j • X j) = R * components X := by
  ext i a
  simp only [components, Matrix.of_apply, Matrix.mul_apply, map_sum, map_smul, sum_inner,
    real_inner_smul_left]

private theorem det_components_ne_zero (hy : y.root ≠ 0) {X : Fin 3 → TangentSpace (𝓡 3) y}
    (hX : LinearIndependent ℝ X) : (components X).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine hv (funext (Fintype.linearIndependent_iff.1 hX v (injective_pointDeriv hy ?_)))
  rw [map_zero, ← sum_inner_pointDeriv]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h2 := congrFun h1 a
  simp only [Matrix.vecMul, dotProduct, components, Matrix.of_apply, Pi.zero_apply] at h2
  rw [map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left, h2, zero_smul]

/-- The determinant of the components of the frames is positive, if it is so on a dense set. -/
private theorem det_components_pos {T : InstantonKnot.MetricFrame (𝓡 3) (DoubleCover ζ) 3}
    {D : Set (DoubleCover ζ)} (hD : Dense D)
    (h : ∀ z ∈ D, 0 < (components fun i => T.frame i z).det) (hy : y.root ≠ 0) :
    0 < (components fun i => T.frame i y).det := by
  set k := T.index y
  have hk : y ∈ T.source k := T.mem_source_index y
  have h1 (z : DoubleCover ζ) :
      (components fun i => T.gauge k i z).det = (components fun i => T.frame i z).det := by
    rw [← one_mul (components fun i => T.frame i z).det, ← (Matrix.mem_specialOrthogonalGroup_iff.1
      (T.turn_mem k z)).2, ← Matrix.det_mul, ← components_sum]
    rfl
  have h2 : ContinuousAt (fun z => (components fun i => T.gauge k i z).det) y := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun a => ?_)
    exact (InstantonKnot.contMDiffAt_frameDeriv (((T.isLocalFrameOn k).contMDiffAt
      (T.isOpen_source k) hk i)) contMDiff_point.contMDiffAt).continuousAt.inner
        (contMDiff_point.continuous.mul continuous_const).continuousAt
  have h3 : (components fun i => T.gauge k i y).det ≠ 0 :=
    det_components_ne_zero hy ((T.isLocalFrameOn k).linearIndependent hk)
  rw [← h1]
  refine (lt_or_gt_of_ne h3).resolve_left fun h4 => ?_
  obtain ⟨z, hz, h5⟩ := ((mem_closure_iff_frequently.1 (hD y)).and_eventually
    (h2.eventually_lt_const h4)).exists
  exact lt_asymm h5 ((h z hz).trans_eq (h1 z).symm)

end DoubleCover

variable {ζ}

/-- **The frames of the sphere belong to its orientation**, if they are positive on a dense set. -/
theorem MetricFrame.isOver_coneSphere {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {V : Set ℍ[ℝ]}
    {R : Gram} (hV : Dense {y : DoubleCover ζ | y.point ∈ V}) (hR : ∀ x ∈ V, 0 < (R x).det)
    (h : ∀ (y : DoubleCover ζ) (i : Fin 3), y.point ∈ V →
      mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) DoubleCover.point y (T.cover.frame i y) =
        ∑ a, R y.point i a • (y.point * imUnit a))
    {o : Manifold.Orientation (𝓡 3) (ConeSphere ζ)}
    (ho : o.Preserves (sphereOrientation 3) (coneSphereDiffeomorph ζ)) : T.IsOver o := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ⟨hn, fun (y : DoubleCover ζ) hy => ?_⟩
  have h1 : 0 < (DoubleCover.components fun i => T.cover.frame i y).det := by
    refine DoubleCover.det_components_pos hV (fun z hz => (hR _ hz).trans_eq
      (congrArg _ (Matrix.ext fun i a => ?_))) (DoubleCover.mem_regular_iff.1 hy)
    refine (inner_sum_smul_mul_imUnit z.norm_point (R z.point i) a).symm.trans ?_
    exact congrArg (fun v : ℍ[ℝ] => ⟪v, z.point * imUnit a⟫) (h z i hz).symm
  set x := coneSphereDiffeomorph ζ y.proj
  refine (frameSign_mfderiv_of_preservesAt (ho y.proj) rfl fun i =>
    mfderiv (𝓡 3) (𝓡 3) DoubleCover.proj y (T.cover.frame (Fin.cast hn i) y)).symm.trans ?_
  refine Eq.trans (congrArg _ (funext fun i => injective_mvfderiv_coe_sphere_three x ?_))
    (InstantonKnot.frameSign_sum_smul (frameSign_quatFrame hn x)
      (R := (DoubleCover.components fun i => T.cover.frame i y).submatrix (finCongr hn)
        (finCongr hn)) (by rwa [Matrix.det_submatrix_equiv_self]))
  refine Quaternion.linearIsometryEquivTuple.symm.injective ?_
  have h2 : DoubleCover.pointDeriv y (T.cover.frame (Fin.cast hn i) y) =
      Quaternion.linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x
          (mfderiv (𝓡 3) (𝓡 3) (coneSphereDiffeomorph ζ) y.proj
            (mfderiv (𝓡 3) (𝓡 3) DoubleCover.proj y (T.cover.frame (Fin.cast hn i) y)))) := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
      Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
    have h3 := L.hasMFDerivAt.comp y
      (((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp y
        (((coneSphereDiffeomorph ζ).contMDiff.mdifferentiable (by simp) y.proj).hasMFDerivAt.comp y
          (DoubleCover.contMDiff_proj.mdifferentiable (by simp) y).hasMFDerivAt))
    have h4 := hasMFDerivAt_unique (DoubleCover.contMDiff_point.mdifferentiable (by simp)
      y).hasMFDerivAt (h3.congr_of_eventuallyEq (.of_forall fun z =>
        (toQuaternion_coneSphereDiffeomorph z.proj).symm))
    exact congrArg (fun A : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => A _) h4
  refine h2.symm.trans ((DoubleCover.sum_inner_pointDeriv _).symm.trans ?_)
  have h3 (a : Fin 3) : Quaternion.linearIsometryEquivTuple.symm
      (quatMul x (EuclideanSpace.single a 1)) = y.point * imUnit a :=
    (InstantonKnot.toQuaternion_quatMul _ a).trans
      (congrArg (· * imUnit a) (toQuaternion_coneSphereDiffeomorph y.proj))
  simp only [map_sum, map_smul]
  exact (Fintype.sum_equiv (finCongr hn) _ _ fun l => congrArg (_ • ·)
    ((congrArg _ (mvfderiv_coe_quatFrame x _)).trans (h3 (finCongr hn l)))).symm

end FurtherProofs.Orbifold

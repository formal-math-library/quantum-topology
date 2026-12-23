/-
Diffeomorphisms of the three-sphere in the left-invariant frame.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.FurtherProofs.SingularForms.PullForm

/-!
# Diffeomorphisms of the 3-sphere in the left-invariant frame

A diffeomorphism of the unit sphere of `ℝ⁴` and its inverse extend to smooth functions on the
quaternions.  Their derivatives at the points of the sphere are given by matrices in the
left-invariant frame.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSphereEquiv`: functions on the quaternions which are inverse to
  each other on the unit sphere.
* `FurtherProofs.InstantonKnot.frameMatrix`: the derivative in the left-invariant frame.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSphereEquiv`: extension of diffeomorphisms.
* `FurtherProofs.InstantonKnot.det_frameMatrix_pos`: diffeomorphisms which keep the orientation.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
open Set Filter Metric SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The smooth functions `Ψ` and `Θ` on the quaternions preserve the unit sphere and are inverse to
each other there. -/
structure IsSphereEquiv (Ψ Θ : ℍ[ℝ] → ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ Ψ
  contDiff_symm : ContDiff ℝ ∞ Θ
  norm_apply {x : ℍ[ℝ]} : ‖x‖ = 1 → ‖Ψ x‖ = 1
  norm_symm_apply {x : ℍ[ℝ]} : ‖x‖ = 1 → ‖Θ x‖ = 1
  left_inv {x : ℍ[ℝ]} : ‖x‖ = 1 → Θ (Ψ x) = x
  right_inv {x : ℍ[ℝ]} : ‖x‖ = 1 → Ψ (Θ x) = x

theorem inner_mul_imUnit (x : ℍ[ℝ]) (a : Fin 3) : ⟪x, x * imUnit a⟫ = 0 := by
  have h := inner_mul_mul_left x 1 (imUnit a)
  rw [mul_one] at h
  rw [h]
  simp [inner_eq_components, re_imUnit]

/-- The derivative of `Ψ` in the left-invariant frame. -/
def frameMatrix (Ψ : ℍ[ℝ] → ℍ[ℝ]) : Gram := fun x =>
  .of fun a b => coframe b (Ψ x) (fderiv ℝ Ψ x (x * imUnit a))

variable {Ψ Θ : ℍ[ℝ] → ℍ[ℝ]} {x v : ℍ[ℝ]}

namespace IsSphereEquiv

theorem symm (h : IsSphereEquiv Ψ Θ) : IsSphereEquiv Θ Ψ :=
  ⟨h.contDiff_symm, h.contDiff, h.norm_symm_apply, h.norm_apply, h.right_inv, h.left_inv⟩

variable (h : IsSphereEquiv Ψ Θ) (hx : ‖x‖ = 1)
include h hx

/-- The derivatives are inverse to each other on tangent vectors. -/
theorem fderiv_fderiv (hv : ⟪x, v⟫ = 0) : fderiv ℝ Θ (Ψ x) (fderiv ℝ Ψ x v) = v := by
  have h1 : HasFDerivAt (fun y => Θ (Ψ y)) ((fderiv ℝ Θ (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
    (h.contDiff_symm.differentiable (by simp) _).hasFDerivAt.comp x
      (h.contDiff.differentiable (by simp) x).hasFDerivAt
  have h2 (a : Fin 3) : fderiv ℝ Θ (Ψ x) (fderiv ℝ Ψ x (x * imUnit a)) = x * imUnit a :=
    (frameDeriv_eq_of_hasFDerivAt a h1).symm.trans
      ((frameDeriv_congr_sphere a (fun y hy => h.left_inv hy) hx).trans (frameDeriv_id a x))
  rw [← sum_coframe_smul hx hv]
  simp only [map_sum, map_smul, h2]

/-- The derivative carries tangent vectors to tangent vectors. -/
theorem inner_fderiv (hv : ⟪x, v⟫ = 0) : ⟪Ψ x, fderiv ℝ Ψ x v⟫ = 0 := by
  have h1 := (h.contDiff.differentiable (by simp) x).hasFDerivAt.norm_sq
  have h2 (a : Fin 3) : ⟪Ψ x, fderiv ℝ Ψ x (x * imUnit a)⟫ = 0 := by
    have h3 := frameDeriv_congr_sphere a (g := fun _ => (1 : ℝ) ^ 2)
      (fun y hy => congrArg (fun r : ℝ => r ^ 2) (h.norm_apply hy)) hx
    rw [frameDeriv_eq_of_hasFDerivAt a h1, frameDeriv_const] at h3
    simpa using h3
  rw [← sum_coframe_smul hx hv]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, h2, mul_zero, Finset.sum_const_zero]

theorem sum_frameMatrix_smul (a : Fin 3) :
    ∑ b, frameMatrix Ψ x a b • (Ψ x * imUnit b) = fderiv ℝ Ψ x (x * imUnit a) :=
  sum_coframe_smul (h.norm_apply hx) (h.inner_fderiv hx (inner_mul_imUnit x a))

/-- The matrices are inverse to each other. -/
theorem frameMatrix_mul : frameMatrix Ψ x * frameMatrix Θ (Ψ x) = 1 := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  ext a c
  have h1 : (frameMatrix Ψ x * frameMatrix Θ (Ψ x)) a c =
      coframe c (Θ (Ψ x)) (fderiv ℝ Θ (Ψ x) (∑ b, frameMatrix Ψ x a b • (Ψ x * imUnit b))) := by
    rw [Matrix.mul_apply, map_sum, map_sum]
    simp only [map_smul]
    rfl
  rw [h1, h.sum_frameMatrix_smul hx, h.fderiv_fderiv hx (inner_mul_imUnit x a), h.left_inv hx,
    coframe_mul _ hx0]
  fin_cases a <;> fin_cases c <;>
    simp [norm_imUnit, inner_eq_components, re_imUnit, imUnit_coords]

end IsSphereEquiv

/-- The matrices depend smoothly on the point. -/
theorem contDiffAt_frameMatrix (hΨ : ContDiff ℝ ∞ Ψ) (hx : Ψ x ≠ 0) (a b : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => frameMatrix Ψ y a b) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Ψ y (y * imUnit a)) x :=
    (hΨ.fderiv_right (m := ∞) le_rfl).contDiffAt.clm_apply (contDiffAt_id.mul contDiffAt_const)
  exact ((hΨ.contDiffAt.norm_sq ℝ).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hx))).mul
    ((hΨ.contDiffAt.mul contDiffAt_const).inner ℝ h1)

/-- The pull-back of a form in the left-invariant frame. -/
theorem pullForm_apply (A : Form) (hx : ‖Ψ x‖ = 1) (a : Fin 3) :
    pullForm Ψ A a x = ∑ b, frameMatrix Ψ x a b • A b (Ψ x) := by
  rw [pullForm, radialForm_apply, hx, inv_one, one_smul]
  rfl

/-- A smooth map on the unit sphere of `ℝ⁴` extends to a smooth function on the quaternions. -/
theorem exists_contDiff_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → F} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) :
    ∃ g : ℍ[ℝ] → F, ContDiff ℝ ∞ g ∧ ∀ x, g (toQuaternion x.1) = f x := by
  have hinj : Function.Injective fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      toQuaternion x := fun x y h =>
    Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)
  set k : ℍ[ℝ] → F := Function.extend
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x) f 0
  have hk (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : k (toQuaternion x) = f x :=
    hinj.extend_apply f 0 x
  have h1 := GaugeAnalysis.smoothOn_sphere hf hk
  refine ⟨fun x => Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) • k (‖x‖⁻¹ • x),
    contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℍ[ℝ]) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      have h := mem_ball_zero_iff.1 hy
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_smul]
    · refine ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
        contDiff_const)).contDiffAt).smul (h1.contDiffAt ?_)
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy)
  · have hx : ‖toQuaternion x‖ = 1 := mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere x)
    simp only [hx, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * 1 ^ 2 - 1 by norm_num),
      inv_one, one_smul, hk]

/-- **Diffeomorphisms of the 3-sphere** extend to smooth functions on the quaternions. -/
theorem exists_isSphereEquiv (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ∃ Ψ Θ, IsSphereEquiv Ψ Θ ∧
    (∀ x, Ψ (toQuaternion x.1) = toQuaternion (Φ x)) ∧
      ∀ x, Θ (toQuaternion x.1) = toQuaternion (Φ.symm x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere
  obtain ⟨Ψ, hΨ, h1⟩ := exists_contDiff_eq (f := fun x => toQuaternion (Φ x))
    (hq.comp Φ.contMDiff)
  obtain ⟨Θ, hΘ, h2⟩ := exists_contDiff_eq (f := fun x => toQuaternion (Φ.symm x))
    (hq.comp Φ.symm.contMDiff)
  have h3 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖toQuaternion x‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere x)
  refine ⟨Ψ, Θ, ⟨hΨ, hΘ, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩, h1, h2⟩ <;>
    obtain ⟨x, rfl⟩ := exists_toQuaternion_eq hx
  · rw [h1, h3]
  · rw [h2, h3]
  · rw [h1, h2, Φ.symm_apply_apply]
  · rw [h2, h1, Φ.apply_symm_apply]

/-- The frame of `Manifold.quatFrame` is the left-invariant one. -/
theorem toQuaternion_quatMul (x : EuclideanSpace ℝ (Fin 4)) (a : Fin 3) :
    toQuaternion (Manifold.quatMul x (EuclideanSpace.single a 1)) = toQuaternion x * imUnit a := by
  have h (i : Fin 4) : ![(toQuaternion x).re, (toQuaternion x).imI, (toQuaternion x).imJ,
      (toQuaternion x).imK] i = x i := by fin_cases i <;> rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  fin_cases a <;> ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, re_imUnit, imUnit_coords, h0, h1, h2, h3] <;>
    simp [toQuaternion, Manifold.quatMul]

/-- **Diffeomorphisms which keep the orientation** have positive determinants in the frame. -/
theorem det_frameMatrix_pos {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΨ : ContDiff ℝ ∞ Ψ)
    (h : ∀ x, Ψ (toQuaternion x.1) = toQuaternion (Φ x))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) Φ p) :
    0 < (frameMatrix Ψ (toQuaternion p)).det := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA, ho⟩ := hp
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
  set ι : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) := Subtype.val
  have hι (q) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ι q :=
    (contMDiff_coe_sphere (m := 1) q).mdifferentiableAt one_ne_zero
  have hL : (fderiv ℝ Ψ (toQuaternion p)).comp (L.comp (mvfderiv (𝓡 3) ι p)) =
      L.comp ((mvfderiv (𝓡 3) ι (Φ p)).comp (mfderiv (𝓡 3) (𝓡 3) Φ p)) := by
    have h1 := (hΨ.differentiable (by simp) (L p)).hasFDerivAt.hasMFDerivAt.comp p
      (L.hasMFDerivAt.comp p (hι p).hasMFDerivAt)
    have h2 := L.hasMFDerivAt.comp p ((hι (Φ p)).hasMFDerivAt.comp p
      (Φ.contMDiff.mdifferentiable (by simp) p).hasMFDerivAt)
    exact hasMFDerivAt_unique (h1.congr_of_eventuallyEq (.of_forall fun y => (h y).symm)) h2
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Manifold.quatFrame p).trans (A.trans (Manifold.quatFrame (Φ p)).symm)
  have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) B
      ((Manifold.Orientation.euclidean 3).toFun 0) =
        (Manifold.Orientation.euclidean 3).toFun 0 := by
    have h2 := (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho
    rw [← Manifold.quatFrame_orientation, ← Manifold.quatFrame_orientation] at h2
    refine (Manifold.Orientation.map_trans_apply _ _ _).trans
      (((Manifold.Orientation.map_trans_apply A _ _).trans (congrArg _ h2)).trans ?_)
    rw [← _root_.Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  have h2 : 0 < LinearMap.det (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    (_root_.Orientation.map_eq_iff_det_pos _ B (Fintype.card_fin _)).1 h1
  have h3 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis B =
        (frameMatrix Ψ (toQuaternion p)).transpose := by
    ext b a
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    refine (Manifold.quatFrame_symm_apply (Φ p) _ b).trans ?_
    have h4 : fderiv ℝ Ψ (toQuaternion p) (toQuaternion p * imUnit a) =
        L (mvfderiv (𝓡 3) ι (Φ p)
          (A (Manifold.quatFrame p (EuclideanSpace.single a 1)))) := by
      rw [hA, ← toQuaternion_quatMul, ← Manifold.mvfderiv_coe_quatFrame]
      exact DFunLike.congr_fun hL (Manifold.quatFrame p (EuclideanSpace.single a 1))
    have h5 : ‖Ψ (toQuaternion p)‖ = 1 := by
      rw [h]
      exact mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere _)
    rw [frameMatrix, Matrix.of_apply, h4, coframe, h5, one_pow, inv_one, one_smul,
      innerSL_apply_apply, h, ← toQuaternion_quatMul, real_inner_comm]
    exact (Quaternion.linearIsometryEquivTuple.symm.inner_map_map _ _).symm
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, h3,
    Matrix.det_transpose] at h2
  exact h2

end FurtherProofs.InstantonKnot

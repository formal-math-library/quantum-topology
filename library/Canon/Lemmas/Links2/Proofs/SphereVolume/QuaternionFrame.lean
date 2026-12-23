import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Published2.GaugeTheory.PureGauge
import Canon.Published2.SphereVolume

/-!
# The quaternion frame of the three-sphere

The volume form and the coframe with which the proofs treat the unit sphere of `ℝ⁴` are the volume
form of the sphere and the coordinates of the Maurer–Cartan form of the unit quaternions.
-/

open Metric Module
open scoped Manifold Quaternion

namespace Published2.Links.SphereVolume

open Manifold

/-- The product of the coframe is the volume form of the unit sphere of `ℝ⁴`. -/
theorem quatVolume_eq [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] :
    quatVolume = Published2.SphereVolume.volumeForm
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  refine ((eq_smul_quatVolume (c := 1) fun p => ?_).trans (funext fun p => one_smul ℝ _)).symm
  have h : Published2.SphereVolume.volumeForm
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation p (quatTriple p) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.volumeForm
        (Fin.cons (p : EuclideanSpace ℝ (Fin 4)) fun i => mvfderiv (𝓡 3)
          (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p (quatTriple p i)) := rfl
  have hv : (Fin.cons (p : EuclideanSpace ℝ (Fin 4)) fun i => mvfderiv (𝓡 3)
      (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)) p (quatTriple p i)) =
      ![(p : EuclideanSpace ℝ (Fin 4)), quatMul p (EuclideanSpace.single 0 1),
        quatMul p (EuclideanSpace.single 1 1), quatMul p (EuclideanSpace.single 2 1)] := by
    funext i
    fin_cases i
    exacts [rfl, mvfderiv_coe_quatFrame p _, mvfderiv_coe_quatFrame p _,
      mvfderiv_coe_quatFrame p _]
  have hp := sum_sq_of_mem_sphere_fin_four p
  rw [h, hv, Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 4) ℝ) rfl,
    Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Basis.toMatrix_apply,
    quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  linear_combination ((p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 + 1) * hp

/-- The form `g⁻¹ dg` of the inclusion of the unit sphere of `ℝ⁴` into the quaternions takes the
frame vector `p a` to the imaginary quaternion `a`. -/
theorem pureGauge_quatFrame (a : EuclideanSpace ℝ (Fin 3)) (p : RoundThree) :
    Published2.GaugeTheory.pureGauge (𝓡 3) (fun q : RoundThree =>
        Quaternion.linearIsometryEquivTuple.symm (q : EuclideanSpace ℝ (Fin 4))) p
      ![quatFrame p a] = ⟨0, a 0, a 1, a 2⟩ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
  have hd : mvfderiv (𝓡 3) (fun q : RoundThree =>
      Quaternion.linearIsometryEquivTuple.symm (q : EuclideanSpace ℝ (Fin 4))) p (quatFrame p a) =
      L (quatMul p a) := by
    have h := mfderiv_comp (I := 𝓡 3) p (g := L)
      (f := (Subtype.val : RoundThree → EuclideanSpace ℝ (Fin 4)))
      L.differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact (congrArg (fun T => T (quatFrame p a)) h).trans
      (congrArg L (mvfderiv_coe_quatFrame p a))
  have hi : Ring.inverse (L p) = star (L p) := by
    rw [Ring.inverse_eq_inv']
    refine inv_eq_of_mul_eq_one_right ?_
    have h : ‖L p‖ = 1 := (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans
      (norm_eq_of_mem_sphere p)
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h, one_mul,
      Quaternion.coe_one]
  have h : Published2.GaugeTheory.pureGauge (𝓡 3) (fun q : RoundThree =>
      Quaternion.linearIsometryEquivTuple.symm (q : EuclideanSpace ℝ (Fin 4))) p ![quatFrame p a] =
      star (L p) * L (quatMul p a) := by
    rw [← hi, ← hd]
    rfl
  have hL : ∀ x, (L x).re = x 0 ∧ (L x).imI = x 1 ∧ (L x).imJ = x 2 ∧ (L x).imK = x 3 :=
    fun x => ⟨rfl, rfl, rfl, rfl⟩
  have hp := sum_sq_of_mem_sphere_fin_four p
  rw [h]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    simp [hL, quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  · ring
  · linear_combination a 0 * hp
  · linear_combination a 1 * hp
  · linear_combination a 2 * hp

/-- The coframe consists of the coordinates of the form `g⁻¹ dg` of the inclusion of the unit sphere
of `ℝ⁴` into the quaternions. -/
theorem quatCoform_eq (a : EuclideanSpace ℝ (Fin 3)) (p : RoundThree) (v : TangentSpace (𝓡 3) p) :
    let θ := Published2.GaugeTheory.pureGauge (𝓡 3) (fun q : RoundThree =>
      Quaternion.linearIsometryEquivTuple.symm (q : EuclideanSpace ℝ (Fin 4))) p ![v]
    quatCoform a p ![v] = a 0 * θ.imI + a 1 * θ.imJ + a 2 * θ.imK := by
  obtain ⟨b, rfl⟩ := (quatFrame p).surjective v
  intro θ
  have hθ : θ = ⟨0, b 0, b 1, b 2⟩ := pureGauge_quatFrame b p
  rw [hθ, quatCoform_quatFrame]
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

end Published2.Links.SphereVolume

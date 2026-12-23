/-
A homeomorphism of the torus preserves orientation exactly when its matrix has determinant one.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Orientation
import Canon.Lemmas.FurtherTheory.TorusAction.LoopMatrix
import Canon.Lemmas.FurtherTheory.TorusAction.SurfaceSign
import Canon.Lemmas.Topology.LocalDegreeBoundedPerturbation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The orientation of homeomorphisms of the torus

A homeomorphism of the torus lifts to a map of the plane at bounded distance from the linear map of
its matrix.  So it preserves orientation when the determinant is positive.

## Main results

* `Torus.homeomorphPreserves_iff`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Surface BordismPresentation BordismPresentation.OneHoledTorus

noncomputable section

namespace Torus

/-- The real linear map of the complex plane with an integer matrix. -/
def planeMap (A : Matrix (Fin 2) (Fin 2) ℤ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin Complex.basisOneI Complex.basisOneI (A.map (Int.castRingHom ℝ)))

theorem det_planeMap (A : Matrix (Fin 2) (Fin 2) ℤ) : (planeMap A).det = A.det := by
  refine (LinearMap.det_toLin _ _).trans ?_
  exact (RingHom.map_det _ _).symm

theorem planeMap_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℂ) :
    planeMap A v = ⟨A 0 0 * v.re + A 0 1 * v.im, A 1 0 * v.re + A 1 1 * v.im⟩ := by
  refine (Matrix.toLin_apply _ _ _ v).trans ?_
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In the two angles a self-map of the torus differs from its linear map by a function on the
torus. -/
theorem exists_anglesTorus_planeMap_add (h : C(Circle × Circle, Circle × Circle)) :
    ∃ B : C(Circle × Circle, ℂ), ∀ v,
      h (anglesTorus v) = anglesTorus (planeMap (loopMatrix h) v + B (anglesTorus v)) := by
  obtain ⟨G₁, h₁⟩ := exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.fst.comp h)
  obtain ⟨G₂, h₂⟩ := exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.snd.comp h)
  refine ⟨⟨fun x => Complex.equivRealProdCLM.symm (loopMatrix h 0 1 * Real.pi + G₁ x,
    loopMatrix h 1 1 * Real.pi + G₂ x - Real.pi), by fun_prop⟩,
    fun v => Prod.ext ((h₁ _).trans ?_) ((h₂ _).trans ?_)⟩ <;>
  · simp only [anglesTorus, planeMap_apply, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    refine congrArg Circle.exp ?_
    simp [loopMatrix, loopClass, ContinuousMap.comp_assoc]
    ring

/-- The two angles preserve orientation. -/
theorem preservesOrientationAt_anglesTorus (v : ℂ) :
    PreservesOrientationAt torusOrientation anglesTorus v :=
  preservesOrientationAt_of_preservesAt (contMDiff_anglesTorus.mdifferentiableAt (by simp))
    (.of_forall fun _ => contMDiff_anglesTorus.continuous.continuousAt) (preservesAt_anglesTorus v)

/-- A homeomorphism of the torus whose matrix has positive determinant preserves orientation. -/
theorem homeomorphPreserves_of_det_pos {h : Circle × Circle ≃ₜ Circle × Circle}
    (hd : 0 < (loopMatrix h).det) : torusOrientation.HomeomorphPreserves torusOrientation h := by
  obtain ⟨B, hB⟩ := exists_anglesTorus_planeMap_add h
  set L := planeMap (loopMatrix h) with hL
  have hLd : 0 < L.det := by rw [hL, det_planeMap]; exact_mod_cast hd
  have hac : Continuous anglesTorus := contMDiff_anglesTorus.continuous
  have hGc : Continuous fun v => L v + B (anglesTorus v) := by fun_prop
  have hLi : Function.Injective L := (L.toContinuousLinearEquivOfDetNeZero hLd.ne').injective
  have hGi : Function.Injective fun v => L v + B (anglesTorus v) := fun v w e => by
    have h1 : anglesTorus v = anglesTorus w :=
      h.injective ((hB v).trans ((congrArg anglesTorus e).trans (hB w).symm))
    simpa only [h1, add_left_inj, hLi.eq_iff] using e
  obtain ⟨C, hC⟩ := (isCompact_univ.image B.continuous).isBounded.exists_norm_le
  refine homeomorphPreserves_of_preservesOrientationAt fun x _ => ?_
  obtain ⟨v, rfl⟩ := surjective_anglesTorus x
  refine ⟨anglesTorus, ball v 1, v, isOpen_ball, mem_ball_self one_pos, hac.continuousOn,
    injOn_anglesTorus v, rfl, preservesOrientationAt_anglesTorus v, ?_⟩
  refine (((preservesOrientationAt_anglesTorus _).comp_right
    (isOrientationPreservingAt_comp_add_iff.1
      (LocalDegree.isOrientationPreservingAt_zero_of_norm_sub_le (hGc.comp (by fun_prop))
        (hGi.comp (add_right_injective v)) hLd (C := ‖L v‖ + C) fun y => ?_)))).congr
    (.of_forall fun w => (hB w).symm)
  rw [map_add, show L v + L y + B (anglesTorus (v + y)) - L y =
    L v + B (anglesTorus (v + y)) by ring]
  exact (norm_add_le _ _).trans (by gcongr; exact hC _ (mem_image_of_mem _ (mem_univ _)))

/-- The reflection of the second circle reverses the orientation of the torus. -/
theorem not_homeomorphPreserves_reflection :
    ¬ torusOrientation.HomeomorphPreserves torusOrientation
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) := fun h => by
  have ha := preservesOrientationAt_anglesTorus 0
  refine not_preservesOrientationAt_conj ha ?_
  rw [map_zero]
  refine (ha.comp_homeomorph contMDiff_anglesTorus.continuous.continuousAt h).congr
    (.of_forall fun w => Prod.ext rfl ?_)
  show (Circle.exp (Real.pi + w.im))⁻¹ = Circle.exp (Real.pi + -w.im)
  rw [← Circle.exp_neg, ← Circle.exp_add_two_pi]
  ring_nf

/-- The matrix of the reflection of the second circle. -/
theorem loopMatrix_reflection :
    loopMatrix ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) = !![1, 0; 0, -1] := by
  rw [← loopMatrix_monomialMap !![1, 0; 0, -1]]
  refine congrArg _ (ContinuousMap.ext fun x => Prod.ext ?_ ?_) <;> simp [monomialMap_apply]

/-- A homeomorphism of the torus preserves orientation exactly when its matrix has determinant
one. -/
theorem homeomorphPreserves_iff {h : Circle × Circle ≃ₜ Circle × Circle} :
    torusOrientation.HomeomorphPreserves torusOrientation h ↔ (loopMatrix h).det = 1 := by
  refine ⟨fun hh => (det_loopMatrix_homeomorph h).resolve_right fun hd => ?_,
    fun hd => homeomorphPreserves_of_det_pos (hd ▸ one_pos)⟩
  set c := (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle) with hc
  have hi : ∀ x : Circle × Circle, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint x := fun _ =>
    BoundarylessManifold.isInteriorPoint
  have hch : torusOrientation.HomeomorphPreserves torusOrientation (c.trans h) := by
    refine homeomorphPreserves_of_det_pos ?_
    rw [loopMatrix_trans, Matrix.det_mul, hd, hc, loopMatrix_reflection]
    simp
  refine not_homeomorphPreserves_reflection ?_
  convert hch.trans_of_isInteriorPoint (hh.symm_of_isInteriorPoint fun y _ => hi _) fun x _ => hi _
  exact Homeomorph.ext fun x => (h.symm_apply_apply _).symm

end Torus

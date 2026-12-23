/-
The sign rule of the outgoing end of a collared bordism.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation

/-!
# The outgoing end of a collared bordism obeys the sign rule of cobordisms

* `FurtherNotions.SurgeryHQFT.boundaryOrientationDet_outEnd_pos`: the rule.
-/

open Module HQFT DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SurgeryHQFT

variable {n : ℕ}

/-- The standard basis, numbered by the dimension of its space. -/
private abbrev stdBasis (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)

/-- The chart sign of an orientation has the sign of the determinant of a positive basis. -/
private theorem sign_ofOrientation_mul_det_pos {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (m : M)
    (C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (hC : C.orientation = o.toFun m) :
    0 < (((SphereCobordism.ofOrientation o).sign m : ℤ) : ℝ) * (stdBasis n).det C := by
  have hne := ((stdBasis n).isUnit_det C).ne_zero
  by_cases h : C.orientation = (stdBasis n).orientation
  · have hs : (SphereCobordism.ofOrientation o).sign m = 1 := if_pos (hC.symm.trans h)
    rw [hs]
    simpa using (Basis.orientation_eq_iff_det_pos (stdBasis n) C).1 h.symm
  · have hs : (SphereCobordism.ofOrientation o).sign m = -1 :=
      if_neg fun h' => h (hC.trans h')
    have h' : ¬ 0 < (stdBasis n).det C := fun h' =>
      h ((Basis.orientation_eq_iff_det_pos (stdBasis n) C).2 h').symm
    rw [hs]
    simpa using lt_of_le_of_ne (not_lt.1 h') hne

/-- The determinant of a frame of a vector that points out of the half-space and of the images of
a frame of its boundary. -/
private theorem det_boundaryFrame
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} (hA : ∀ v, A v 0 = 0)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n))}
    {C : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1))}
    (hC : ∀ i, C (Fin.cast h i.succ) = A (b i)) :
    (stdBasis (n + 1)).det C =
      -C (Fin.cast h 0) 0 * ((stdBasis n).det b * boundaryOrientationDet A) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdBasis n).constr ℝ b).toContinuousLinearMap
  have hb : ∀ j, L (stdBasis n j) = b j := (stdBasis n).constr_basis ℝ b
  have hL : LinearMap.det L.toLinearMap = (stdBasis n).det b := by
    rw [← LinearMap.det_toMatrix (stdBasis n), Basis.det_apply]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    exact congrArg (fun v => (stdBasis n).repr v i) (hb j)
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ≃ Fin (n + 1) :=
    finCongr finrank_euclideanSpace_fin
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => C (e.symm j) i
  have hT : (stdBasis (n + 1)).det C = T.det := by
    rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self e T]
    rfl
  have hS : ∀ i (k : Fin n), T i k.succ = A (L (EuclideanSpace.single k 1)) i := fun i k => by
    have h1 : L (EuclideanSpace.single k 1) = b (Fin.cast finrank_euclideanSpace_fin.symm k) := by
      rw [← hb]
      simp
    rw [h1, ← hC]
    rfl
  rw [← hL, ← boundaryOrientationDet_comp_right hA, hT, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by simp [hS, hA]]
  rw [boundaryOrientationDet, Matrix.det_succ_row_zero (Matrix.of _), Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp [hA]]
  have h0 : T 0 0 = C (Fin.cast h 0) 0 := rfl
  have hm : T.submatrix Fin.succ (Fin.succAbove 0) = (Matrix.of fun i : Fin (n + 1) =>
      Fin.cons (-EuclideanSpace.single 0 1 i : ℝ) fun k =>
        (A.comp L) (EuclideanSpace.single k 1) i).submatrix Fin.succ (Fin.succAbove 0) := by
    ext i k
    simp [hS]
  rw [h0, hm]
  simp

/-- The outgoing end of a collared bordism obeys the sign rule of cobordisms. -/
theorem boundaryOrientationDet_outEnd_pos [NeZero n] {M N : BordismB.ClosedOrientedManifold n}
    (V : BordismB M N) (s : ManifoldOrientation (𝓡 n) N.carrier)
    (hs : s.toOrientation = N.orientation) (y : N.carrier) :
    0 < ((((SphereCobordism.ofOrientation V.orientation).sign (V.outEnd y) * s.sign y : ℤˣ) :
        ℤ) : ℝ) * boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) V.outEnd y) := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := by
    rw [finrank_euclideanSpace_fin]
    exact ⟨0⟩
  let b := (stdBasis n).adjustToOrientation (N.orientation.toFun y)
  have hb : b.orientation = N.orientation.toFun y := Basis.orientation_adjustToOrientation _ _
  obtain ⟨C, hC, hC0, hCi⟩ : ∃ C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))), C.orientation = V.orientation.toFun (V.outEnd y) ∧
        C (Fin.cast h 0) = V.outCollarDeriv y (-(EuclideanSpace.single 0 1), 0) ∧
          ∀ i, C (Fin.cast h i.succ) = V.outCollarDeriv y (0, b i) :=
    V.exists_basis_outCollarDeriv y h b hb
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) V.outEnd y
  have hA : ∀ v, A v 0 = 0 := fun v =>
    Manifold.mfderiv_apply_zero_eq_zero (I := 𝓡 n) (j := V.outEnd) (x := y)
      ((V.contMDiff_outEnd.mdifferentiable (by simp)) y)
      (BoundarylessManifold.isInteriorPoint' y) (V.isBoundaryPoint_outEnd y) v
  have hW := sign_ofOrientation_mul_det_pos V.orientation (V.outEnd y) C hC
  rw [det_boundaryFrame hA h fun i => (hCi i).trans (V.mfderiv_outEnd_apply y (b i)).symm,
    hC0] at hW
  set a : ℝ := (V.outCollarDeriv y (EuclideanSpace.single 0 1, 0)) 0 with ha
  have hapos : 0 < a := V.outCollarDeriv_apply_zero_pos y
  have hsb : 0 < ((s.sign y : ℤ) : ℝ) * (stdBasis n).det b := by
    have hb' : b.orientation = s.toOrientation.toFun y := by rw [hs]; exact hb
    have hn := ((stdBasis n).isUnit_det b).ne_zero
    obtain h1 | h1 := Int.units_eq_one_or (s.sign y)
    · rw [h1]
      simpa using (Basis.orientation_eq_iff_det_pos (stdBasis n) b).1
        (hb'.trans (if_pos h1)).symm
    · have h2 : b.orientation = -(stdBasis n).orientation :=
        hb'.trans (if_neg (by rw [h1]; decide))
      have h3 : ¬ 0 < (stdBasis n).det b := fun h' => Module.Ray.ne_neg_self _
        (((Basis.orientation_eq_iff_det_pos (stdBasis n) b).2 h').trans h2)
      rw [h1]
      simpa using lt_of_le_of_ne (not_lt.1 h3) hn
  rw [Units.val_mul, Int.cast_mul]
  set σ : ℝ := (((SphereCobordism.ofOrientation V.orientation).sign (V.outEnd y) : ℤ) : ℝ)
  set τ : ℝ := ((s.sign y : ℤ) : ℝ)
  set d := (stdBasis n).det b
  change 0 < σ * τ * boundaryOrientationDet A
  have hneg : ((-(EuclideanSpace.single 0 1), 0) : EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin n)) = -(EuclideanSpace.single 0 1, 0) := by simp
  rw [hneg, map_neg, PiLp.neg_apply, neg_neg, ← ha] at hW
  have hd : d ≠ 0 := fun h0 => by simp [h0] at hsb
  have hp := mul_pos hW hsb
  rw [show σ * (a * (d * boundaryOrientationDet A)) * (τ * d) =
      (a * d ^ 2) * (σ * τ * boundaryOrientationDet A) by ring] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end FurtherNotions.SurgeryHQFT

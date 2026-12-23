/-
The spin structure of the unit sphere in space.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.FlatTorusSpin
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Tangle.Higher.SphereFraming

/-!
# The spin structure of the sphere

A frame of the unit sphere `S²` at a point `x` gives the matrix with the columns `x` and the images
in space of the two vectors of the frame.  It has a positive determinant, and turning the frame
turns the last two columns.  So the sign of the paths of positive matrices is a spin structure in
rigid form on the sphere.

## Main results

* `Manifold.Sphere.nonempty_rigidSpinStructure`
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold.Sphere

/-- The coordinate with the index `a` of the image in space of a tangent vector of the sphere. -/
def spaceCoord (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) (a : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).comp
    (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
        EuclideanSpace ℝ (Fin (2 + 1))) x)

/-- The matrix with the columns `x` and the images in space of the vectors of a frame of the
sphere at `x`. -/
def columns (p : OrientedFrameBundle (sphereOrientation 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a => Fin.cons ((p.1.1 : EuclideanSpace ℝ (Fin (2 + 1))) a) fun i : Fin 2 =>
    spaceCoord p.1.1 a (OrientedFrameBundle.vec p (FlatTorus.blockIndex.symm i))

/-- The first column is the base point of the frame. -/
theorem columns_zero (p : OrientedFrameBundle (sphereOrientation 2)) (a : Fin 3) :
    columns p a 0 = (p.1.1 : EuclideanSpace ℝ (Fin (2 + 1))) a :=
  rfl

/-- The other columns are the images in space of the vectors of the frame. -/
theorem columns_succ (p : OrientedFrameBundle (sphereOrientation 2)) (a : Fin 3) (i : Fin 2) :
    columns p a i.succ =
      spaceCoord p.1.1 a (OrientedFrameBundle.vec p (FlatTorus.blockIndex.symm i)) :=
  rfl

/-- The matrix of a positive frame has a positive determinant. -/
theorem det_columns_pos (p : OrientedFrameBundle (sphereOrientation 2)) : 0 < (columns p).det := by
  obtain ⟨b, hb, hv⟩ := p.2
  have h := (basis_orientation_eq_sphereOrientation_iff 2 p.1.1 b).1 hb
  have hvec : ∀ k, OrientedFrameBundle.vec p k = b k := fun k => by
    change (p.1.2 k).2 = b k
    rw [hv k]
  rw [Basis.det_apply] at h
  refine h.trans_eq (congrArg Matrix.det (Matrix.ext fun a k => ?_))
  refine Fin.cases rfl (fun i => ?_) k
  rw [columns_succ, hvec]
  rfl

/-- The matrix of a frame depends continuously on the frame. -/
theorem continuous_columns : Continuous columns := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  refine continuous_pi fun a => continuous_pi fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  · have h1 : Continuous fun p : OrientedFrameBundle (sphereOrientation 2) =>
        p.1.2 (finCongr finrank_euclideanSpace_fin.symm i) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    have h2 := HigherTangle.continuous_mvfderiv_apply
      (I := 𝓡 2) (f := (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
        EuclideanSpace ℝ (Fin (2 + 1)))) contMDiff_coe_sphere
    refine ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (h2.comp h1)).congr fun p => ?_
    obtain ⟨b, hb, hv⟩ := p.2
    have e : (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).1 = p.1.1 := by rw [hv]
    show spaceCoord (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).1 a
      (p.1.2 (finCongr finrank_euclideanSpace_fin.symm i)).2 = spaceCoord p.1.1 a _
    rw [e]
    rfl

/-- The matrix of a frame, as a matrix of positive determinant. -/
def frameMatrix : C(OrientedFrameBundle (sphereOrientation 2), ↥(Matrix.DetPos (Fin 3))) where
  toFun p := ⟨columns p, det_columns_pos p⟩
  continuous_toFun := continuous_columns.subtype_mk _

/-- A turn of a frame is a turn of the last two columns of its matrix. -/
theorem frameMatrix_rotationLoop (p : OrientedFrameBundle (sphereOrientation 2))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h : i ≠ j) (z : Circle) :
    frameMatrix (OrientedFrameBundle.rotationLoop p i j h z) =
      frameMatrix p * Matrix.rotationLoop (FlatTorus.blockIndex i).succ
        (FlatTorus.blockIndex j).succ
        (fun e => h (FlatTorus.blockIndex.injective (Fin.succ_injective _ e))) z := by
  rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop]
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [Matrix.DetPos.coe_mul]
  show columns (OrientedFrameBundle.frameOfMatrix p _) a b =
    (columns p * Matrix.planeRotation (FlatTorus.blockIndex i).succ (FlatTorus.blockIndex j).succ
      (z : ℂ)) a b
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hj : ∀ l, (FlatTorus.blockIndex i).succ = Fin.succ l ↔ i = FlatTorus.blockIndex.symm l :=
    fun l => by
      rw [Fin.succ_inj]
      exact Equiv.eq_symm_apply _ |>.symm
  have hk : ∀ l, (FlatTorus.blockIndex j).succ = Fin.succ l ↔ j = FlatTorus.blockIndex.symm l :=
    fun l => by
      rw [Fin.succ_inj]
      exact Equiv.eq_symm_apply _ |>.symm
  refine Fin.cases ?_ (fun b' => ?_) b
  · refine Eq.trans ?_ (show columns p a 0 = _ from ?_)
    · rfl
    · simp [Matrix.planeRotation_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · have key : ∀ (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))
        (c : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ),
        spaceCoord p.1.1 a (∑ l, c l • v l) = ∑ l, spaceCoord p.1.1 a (v l) * c l := fun v c => by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    refine (key (fun l => OrientedFrameBundle.vec p l) fun l =>
      Matrix.planeRotation i j (z : ℂ) l (FlatTorus.blockIndex.symm b')).trans ?_
    rw [Matrix.planeRotation_apply, if_neg (Fin.succ_ne_zero _).symm,
      if_neg (Fin.succ_ne_zero _).symm, if_neg (Fin.succ_ne_zero _).symm, mul_zero, zero_add]
    refine (Equiv.sum_comp FlatTorus.blockIndex.symm _).symm.trans
      (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
    simp only [Matrix.planeRotation_apply, eq_comm (a := Fin.succ l), hj, hk, Fin.succ_inj,
      eq_comm (a := FlatTorus.blockIndex.symm l), Equiv.apply_eq_iff_eq]

/-- **The sphere has a spin structure in rigid form.** -/
theorem nonempty_rigidSpinStructure : Nonempty (RigidSpinStructure (sphereOrientation 2)) := by
  obtain ⟨τ, hτ, -⟩ := Matrix.exists_transport_detPos (n := 3) rfl
  refine ⟨.ofTransport (τ.comap frameMatrix) fun p i j h =>
    (τ.toFun_congr _ _ fun t => ?_).trans
      (hτ (frameMatrix p) (FlatTorus.blockIndex i).succ (FlatTorus.blockIndex j).succ
        fun e => h (FlatTorus.blockIndex.injective (Fin.succ_injective _ e)))⟩
  exact frameMatrix_rotationLoop p i j h _

end Manifold.Sphere

end

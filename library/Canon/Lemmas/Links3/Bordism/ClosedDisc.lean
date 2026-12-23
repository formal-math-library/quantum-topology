/-
The closed unit disc as the bordism `BordismB.disc`.
-/
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The closed unit disc and its radial collar

The closed unit disc `D²`, as a manifold with boundary, is diffeomorphic to the underlying manifold
of the bordism `BordismB.disc`, by a diffeomorphism that preserves orientation and carries the
collar of the bordism to the radial collar `(t, u) ↦ (1 - arctan t / π) u`.

## Main definitions and results

* `Published3.Links.ClosedDisc.diffeomorph`: the diffeomorphism with `BordismB.disc`.
* `Published3.Links.ClosedDisc.preserves_diffeomorph`: it preserves orientation.
* `Published3.Links.ClosedDisc.val_diffeomorph_outCollar`: the collar of the disc.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set

noncomputable section

namespace Published3.Links.ClosedDisc

/-- The complex plane as the Euclidean plane, with the coordinates `(re z, im z)`. -/
def plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The identification of the complex plane with the Euclidean plane preserves orientation. -/
theorem preserves_plane :
    PlanarDomain.planeOrientation.Preserves (Orientation.euclidean 2) plane := by
  intro z
  refine ⟨plane.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun plane.toContinuousLinearEquiv.fderiv v).symm
  · have hb : Complex.basisOneI.map plane.toLinearEquiv =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      ext i j
      rw [Module.Basis.map_apply, ← Complex.toBasis_orthonormalBasisOneI]
      fin_cases i <;> fin_cases j <;> simp [plane]
    have h1 : _root_.Orientation.map (Fin 2) plane.toLinearEquiv Complex.orientation =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
      rw [← hb, Module.Basis.orientation_map]
      rfl
    show _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) _
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    rw [← h1]
    rfl

/-- The inclusion of the disc in the complex plane. -/
def discVal : disc.carrier → ℂ := disc_spec.choose

theorem discVal_spec : disc.IsStandardDisc discVal := disc_spec.choose_spec

theorem norm_discVal_le (x : disc.carrier) : ‖discVal x‖ ≤ 1 := by
  have h : discVal x ∈ range discVal := mem_range_self x
  rw [discVal_spec.2.1] at h
  exact mem_closedBall_zero_iff.1 h

theorem exists_discVal_eq (y : Published2.ClosedBall 2) : ∃ x, discVal x = plane.symm y.val := by
  have h : plane.symm y.val ∈ range discVal := by
    rw [discVal_spec.2.1, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 y.2
  exact h

/-- The bijection between the disc and the closed ball of the Euclidean plane. -/
def equiv : disc.carrier ≃ Published2.ClosedBall 2 where
  toFun x := Published2.ClosedBall.mk (plane (discVal x))
    ((plane.norm_map _).trans_le (norm_discVal_le x))
  invFun y := (exists_discVal_eq y).choose
  left_inv _ := discVal_spec.1.1 ((exists_discVal_eq _).choose_spec.trans
    (plane.symm_apply_apply _))
  right_inv y := Subtype.ext ((congrArg plane (exists_discVal_eq y).choose_spec).trans
    (plane.apply_symm_apply _))

/-- **The disc is the closed unit ball of the plane**, as a manifold with boundary. -/
def diffeomorph : disc.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Published2.ClosedBall 2 where
  toEquiv := equiv
  contMDiff_toFun := Published2.ClosedBall.isSmoothDomain.contMDiff_of_comp
    (plane.contDiff.contMDiff.comp discVal_spec.1.isSmoothDomain.contMDiff)
  contMDiff_invFun := by
    refine discVal_spec.1.isSmoothDomain.contMDiff_of_comp ?_
    have h : discVal ∘ equiv.symm = plane.symm ∘ Published2.ClosedBall.val :=
      funext fun y => (exists_discVal_eq y).choose_spec
    rw [h]
    exact plane.symm.contDiff.contMDiff.comp Published2.ClosedBall.isSmoothDomain.contMDiff

theorem val_diffeomorph (x : disc.carrier) : (diffeomorph x).val = plane (discVal x) := rfl

/-- The identification of the disc with the closed ball preserves orientation. -/
theorem preserves_diffeomorph :
    disc.orientation.Preserves (Published2.ClosedBall.orientation 2) diffeomorph := by
  intro x
  refine Orientation.PreservesAt.of_comp_left (g := Published2.ClosedBall.val)
    (Published2.ClosedBall.preserves_val (diffeomorph x)) ?_
    (Published2.ClosedBall.isSmoothDomain.contMDiff.mdifferentiable (by simp) _)
    (diffeomorph.mdifferentiable (by simp) x)
  exact Orientation.PreservesAt.comp (f := discVal) (g := plane) (preserves_plane (discVal x))
    (discVal_spec.1.preserves x)
    ((plane.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _)
    (discVal_spec.1.isSmoothDomain.contMDiff.mdifferentiable (by simp) x)

/-- The collar of the bordism is the radial collar of the closed ball: the point at height `t` over
the point `u` of the unit circle is `(1 - arctan t / π) u`. -/
theorem val_diffeomorph_outCollar (p : EuclideanHalfSpace 1 × Circle) :
    (diffeomorph (disc.outCollar p)).val =
      (1 - Real.arctan (p.1.1 0) / Real.pi) • plane p.2 := by
  rw [val_diffeomorph, discVal_spec.2.2 p, ← map_smul, Complex.real_smul]

/-- The points of the radial collar lie in the closed ball. -/
theorem norm_collar_le (p : EuclideanHalfSpace 1 × Circle) :
    ‖(1 - Real.arctan (p.1.1 0) / Real.pi) • Complex.orthonormalBasisOneI.repr (p.2 : ℂ)‖ ≤ 1 :=
  (congrArg norm (val_diffeomorph_outCollar p)).symm.trans_le
    (mem_closedBall_zero_iff.1 (diffeomorph (disc.outCollar p)).2)

end Published3.Links.ClosedDisc

import Mathlib.Algebra.Lie.Abelian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The Lie algebra of `ℂˣ` is abelian

The group `ℂˣ` of nonzero complex numbers is a real Lie group, an open subset of `ℂ`. The
left-invariant vector field of `v ∈ ℂ` is `z ↦ z v`, and two such fields commute, so the Lie
bracket of the Lie algebra of `ℂˣ` vanishes.

The chart of `ℂˣ` is the inclusion `Units.val` into `ℂ`, so a function on `ℂˣ` that is the
restriction of a function on `ℂ` is differentiated as in `ℂ` (`hasMFDerivAt_comp_val`); in
particular the inclusion has the identity as its derivative (`mfderiv_val`). The left-invariant
vector fields are therefore the pullbacks along the inclusion of the linear vector fields
`w ↦ v w` of `ℂ`, whose Lie bracket is `v (w ·) - w (v ·) = 0`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.UnitsComplex

/-- A function on `ℂˣ` that is the restriction of a function `F` on `ℂ` has at `u`, in the chart
`Units.val`, the derivative of `F` at `u`. -/
theorem hasMFDerivAt_comp_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}
    {F' : ℂ →L[ℝ] E} (u : ℂˣ) (hF : HasFDerivAt F F' (u : ℂ)) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w : ℂˣ => F w) u F' := by
  have key : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u fun w : ℂˣ => F w) F'
      (u : ℂ) := by
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds u.ne_zero] with w hw
    have hsymm : (extChartAt 𝓘(ℝ, ℂ) u).symm w = Units.mk0 w hw :=
      (chartAt ℂ u).left_inv (x := Units.mk0 w hw) (Set.mem_univ _)
    simp only [writtenInExtChartAt, Function.comp_apply, hsymm, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, Units.val_mk0]
  exact ⟨hF.continuousAt.comp Units.continuous_val.continuousAt, key.hasFDerivWithinAt⟩

/-- The derivative of the inclusion of `ℂˣ` into `ℂ` is the identity of `ℂ`. -/
theorem mfderiv_val (u : ℂˣ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ) u = ContinuousLinearMap.id ℝ ℂ :=
  (hasMFDerivAt_comp_val u (hasFDerivAt_id _)).mfderiv

/-- The value at `z` of the left-invariant vector field of `v` on `ℂˣ` is `z v`. -/
theorem mulInvariantVectorField_apply (v : ℂ) (z : ℂˣ) :
    mulInvariantVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) v z = (z : ℂ) * v := by
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val ∘ fun w : ℂˣ => z * w) 1 =
      ContinuousLinearMap.mul ℝ ℂ (z : ℂ) :=
    (hasMFDerivAt_comp_val (F := fun w => (z : ℂ) * w) 1
      (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)).hasFDerivAt).mfderiv
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val ∘ fun w : ℂˣ => z * w) 1 =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ) (z * 1)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂˣ => z * w) 1) :=
    mfderiv_comp (I' := 𝓘(ℝ, ℂ)) (1 : ℂˣ)
      (hasMFDerivAt_comp_val _ (hasFDerivAt_id _)).mdifferentiableAt
      ((contMDiff_mul_left (I := 𝓘(ℝ, ℂ)) (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  exact ((congrArg
    (fun φ : ℂ →L[ℝ] ℂ => φ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂˣ => z * w) 1 v))
    (mfderiv_val (z * 1))).symm.trans (DFunLike.congr_fun h2 v).symm).trans
    (DFunLike.congr_fun h1 v)

set_option backward.isDefEq.respectTransparency false in
/-- The left-invariant vector field of `v` on `ℂˣ` is the pullback, along the inclusion of `ℂˣ`
into `ℂ`, of the linear vector field `w ↦ v w` on `ℂ`. -/
theorem mulInvariantVectorField_eq_mpullback (v : ℂ) :
    mulInvariantVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) v =
      VectorField.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ)
        (fun w : ℂ => ContinuousLinearMap.mul ℝ ℂ v w) := by
  funext z
  rw [VectorField.mpullback_apply, mfderiv_val, mulInvariantVectorField_apply]
  have h : (ContinuousLinearMap.id ℝ ℂ).inverse = ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.inverse_id
  rw [h]
  exact mul_comm (z : ℂ) v

set_option backward.isDefEq.respectTransparency false in
/-- The Lie algebra of the real Lie group `ℂˣ` is abelian. -/
theorem isLieAbelian : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, ℂ) ℂˣ) := by
  refine ⟨fun v w => ?_⟩
  have hV : ∀ a : ℂ, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun x : ℂ => (⟨x, ContinuousLinearMap.mul ℝ ℂ a x⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))
      ((1 : ℂˣ) : ℂ) := fun a =>
    (contMDiffAt_vectorSpace_iff_contDiffAt.2
      (ContinuousLinearMap.mul ℝ ℂ a).contDiff.contDiffAt).mdifferentiableAt one_ne_zero
  rw [GroupLieAlgebra.bracket_def, mulInvariantVectorField_eq_mpullback v,
    mulInvariantVectorField_eq_mpullback w,
    ← VectorField.mpullback_mlieBracket (n := minSmoothness ℝ 2) (hV v) (hV w)
      Units.contMDiff_val.contMDiffAt le_rfl,
    VectorField.mpullback_apply, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ,
    VectorField.lieBracket_eq]
  simp [mul_comm]

end LieGroup.UnitsComplex

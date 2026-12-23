/-
The rotations of the full turn form a loop which is not null-homotopic in the rotation group.
-/
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.InstantonFloer.AxisRotationLoop

/-!
# The loop of the full turn

Along the edge of the interval of parameters the rotations of the full turn begin and end at the
identity.  This loop of rotations of three-space is not null-homotopic relative to its ends: up to
transposition and a cyclic change of coordinates it is one turn about the first axis, which lifts
to a path of unit quaternions from `1` to `-1`.

## Main definitions and results

* `HigherFusion.fullTurnLoop`: the rotations of the full turn along the edge, as a loop at `1`.
* `HigherFusion.not_homotopic_fullTurnLoop`: it is not homotopic to the constant loop.
-/

open HigherBord
open scoped Matrix Real

noncomputable section

namespace HigherFusion

/-- The point of the edge of the extended interval at a time. -/
def edgePoint (t : unitInterval) : ExtSimplex 1 :=
  ⟨![1 - (t : ℝ), t], by simp [Fin.sum_univ_two]⟩

/-- The point of the edge is continuous in the time. -/
theorem continuous_edgePoint : Continuous edgePoint := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i <;> simp <;> fun_prop

/-- The rotations of the full turn, as matrices along the edge. -/
theorem rotationMatrix_turnRotations (t : unitInterval) :
    rotationMatrix (fullTurnPicture.rot (edgePoint t)) =
      !![Real.cos (2 * π * t), Real.sin (2 * π * t), 0;
        -Real.sin (2 * π * t), Real.cos (2 * π * t), 0; 0, 0, 1] := by
  change axisMatrix (turnAngle (edgePoint t)) = _
  simp [axisMatrix, turnAngle, edgePoint]

/-- A rotation with matrix `1` is the identity. -/
theorem eq_one_of_rotationMatrix {g : Matrix.rotationGroup 3} (h : rotationMatrix g = 1) :
    g = 1 :=
  Subtype.ext (Subtype.ext h)

/-- **The loop of the full turn**: its rotations along the edge of parameters. -/
def fullTurnLoop : Path (1 : Matrix.rotationGroup 3) 1 where
  toFun t := fullTurnPicture.rot (edgePoint t)
  continuous_toFun := fullTurnPicture.rot.continuous.comp continuous_edgePoint
  source' := eq_one_of_rotationMatrix (by
    rw [rotationMatrix_turnRotations]
    simp [← Matrix.one_fin_three])
  target' := eq_one_of_rotationMatrix (by
    rw [rotationMatrix_turnRotations]
    simp [← Matrix.one_fin_three])

/-- The cyclic change of coordinates carrying the last axis to the first. -/
def axisShift : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- Transposition in cyclically changed coordinates, as a map to the special orthogonal group. -/
def shiftedTranspose : C(Matrix.rotationGroup 3, InstantonFloer.SO3) where
  toFun g := ⟨(rotationMatrix g)ᵀ.submatrix axisShift axisShift,
    Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (by
      have h : (rotationMatrix g)ᵀ * rotationMatrix g = 1 :=
        (Matrix.mem_orthogonalGroup_iff' _ _).1 g.1.2
      rw [Matrix.transpose_submatrix, Matrix.transpose_transpose,
        Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]), by
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
      exact g.2⟩⟩
  continuous_toFun := by
    have h : Continuous rotationMatrix := continuous_subtype_val.comp continuous_subtype_val
    exact Continuous.subtype_mk ((h.matrix_transpose).matrix_submatrix _ _) _

/-- The changed loop is one turn about the first axis. -/
theorem shiftedTranspose_fullTurnLoop (t : unitInterval) :
    shiftedTranspose (fullTurnLoop t) =
      InstantonFloer.axisRotation (Circle.exp (2 * π * t)) := by
  refine Subtype.ext ?_
  change (rotationMatrix (fullTurnPicture.rot (edgePoint t)))ᵀ.submatrix axisShift axisShift =
    InstantonFloer.axisRotationMatrix _
  have h : (Circle.exp (2 * π * t) : ℂ) = Complex.exp ((2 * π * t : ℝ) * Complex.I) :=
    Circle.coe_exp _
  rw [rotationMatrix_turnRotations]
  ext i j
  simp only [InstantonFloer.axisRotationMatrix, h, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  fin_cases i <;> fin_cases j <;> simp [axisShift]

/-- **The full turn is not trivial in the fundamental group of the rotations**: the loop of its
rotations is not homotopic to the constant loop relative to the ends. -/
theorem not_homotopic_fullTurnLoop :
    ¬ fullTurnLoop.Homotopic (Path.refl (1 : Matrix.rotationGroup 3)) := by
  rintro ⟨F⟩
  have h₀ : shiftedTranspose 1 = InstantonFloer.axisRotation 1 := by
    have h := shiftedTranspose_fullTurnLoop 0
    rw [fullTurnLoop.source] at h
    simpa using h
  refine InstantonFloer.not_nullhomotopic_axisRotation
    ((FundamentalGroup.circleLoop_homotopic_refl_iff _).1
      ⟨{ toFun := fun q => shiftedTranspose (F q)
         continuous_toFun := shiftedTranspose.continuous.comp F.continuous
         map_zero_left := fun t => (congrArg shiftedTranspose (F.apply_zero t)).trans
           (shiftedTranspose_fullTurnLoop t)
         map_one_left := fun t => (congrArg shiftedTranspose (F.apply_one t)).trans h₀
         prop' := fun s t ht => (congrArg shiftedTranspose (F.eq_fst s ht)).trans
           (shiftedTranspose_fullTurnLoop t) }⟩)

end HigherFusion

/-
The identity component of the real orthogonal group.
-/
import Canon.Lemmas.CobordismGeneral.GeneralLinear.OrthogonalRetraction
import Canon.Lemmas.Matrix.DetPosConnected

/-!
# The identity component of the orthogonal group

The determinant takes only the values `1` and `-1` on `O(n)`, so it is constant on each connected
component.  An orthogonal matrix of determinant one is joined to the unit among the matrices of
positive determinant, and the Gram–Schmidt retraction carries the path into `O(n)`.

## Main results

* `FurtherTheory.mem_connectedComponent_one_iff_det_eq_one`: the identity component of `O(n)`
  consists of the matrices of determinant one.
-/

noncomputable section

open Matrix CobordismGeneral HigherBord

namespace FurtherTheory

variable {n : ℕ}

/-- An orthogonal matrix has determinant one or minus one. -/
theorem det_eq_one_or_eq_neg_one (g : orthogonalGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (g : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 g.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- An orthogonal matrix of determinant one is joined to the unit by a path in `O(n)`. -/
theorem joined_one_of_det_eq_one {g : orthogonalGroup (Fin n) ℝ}
    (hg : (g : Matrix (Fin n) (Fin n) ℝ).det = 1) : Joined 1 g := by
  have hpos : (g : Matrix (Fin n) (Fin n) ℝ) ∈ DetPos (Fin n) := by
    change 0 < (g : Matrix (Fin n) (Fin n) ℝ).det
    rw [hg]
    exact one_pos
  obtain ⟨γ, hγ⟩ := (joinedIn_detPos_one hpos).symm
  let u : unitInterval → GL (Fin n) ℝ := fun t =>
    nonsingInvUnit (γ t) (isUnit_iff_ne_zero.2 (ne_of_gt (hγ t)))
  have hu : Continuous u := continuous_generalLinearGroup γ.continuous
  have hu₀ : u 0 = orthogonalToGLHom n (1 : orthogonalGroup (Fin n) ℝ) := Units.ext γ.source
  have hu₁ : u 1 = orthogonalToGLHom n g := Units.ext γ.target
  exact ⟨{ toFun := fun t => orthogonalRetraction n (u t)
           continuous_toFun := (orthogonalRetraction n).continuous.comp hu
           source' := by rw [hu₀, orthogonalRetraction_orthogonalToGLHom]
           target' := by rw [hu₁, orthogonalRetraction_orthogonalToGLHom] }⟩

/-- The identity component of `O(n)` consists of the matrices of determinant one. -/
theorem mem_connectedComponent_one_iff_det_eq_one (g : orthogonalGroup (Fin n) ℝ) :
    g ∈ connectedComponent (1 : orthogonalGroup (Fin n) ℝ) ↔
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rcases det_eq_one_or_eq_neg_one g with h | h
    · exact h
    exfalso
    have hc : Continuous fun s : orthogonalGroup (Fin n) ℝ =>
        (s : Matrix (Fin n) (Fin n) ℝ).det :=
      Continuous.matrix_det continuous_subtype_val
    obtain ⟨s, -, hs⟩ := isPreconnected_connectedComponent.intermediate_value hg
      mem_connectedComponent hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g : Matrix (Fin n) (Fin n) ℝ).det
        ((1 : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det by
          rw [h, OneMemClass.coe_one, Matrix.det_one]
          norm_num)
    rcases det_eq_one_or_eq_neg_one s with h' | h' <;> simp_all
  · obtain ⟨γ⟩ := joined_one_of_det_eq_one hg
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩
      ⟨1, γ.target⟩

end FurtherTheory

/-
A rotation of three-space of order three, and the failure of commutativity in the rotation group.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration

/-!
# A rotation of order three

* `InstantonFloer.rotationCycle`: the rotation of three-space that permutes the coordinate axes
  cyclically.
* `InstantonFloer.rotationCycle_ne_inv`: it is not its own inverse.
* `InstantonFloer.rotationCycle_mul_rotationPi_ne`: it does not commute with the half-turn about
  the first axis.
-/

noncomputable section

namespace InstantonFloer

/-- The rotation of three-space by a third of a turn about the diagonal, which permutes the
coordinate axes cyclically: `e₀ ↦ e₁ ↦ e₂ ↦ e₀`. -/
def rotationCycle : SO3 :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]),
      by simp [Matrix.det_fin_three]⟩⟩

/-- The matrix of the rotation that permutes the coordinate axes cyclically. -/
theorem coe_rotationCycle :
    (rotationCycle : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, 1; 1, 0, 0; 0, 1, 0] :=
  rfl

/-- The rotation that permutes the coordinate axes cyclically is not its own inverse. -/
theorem rotationCycle_ne_inv : rotationCycle ≠ rotationCycle⁻¹ := by
  intro h
  have h' := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 2) h
  have hinv : ((rotationCycle⁻¹ : SO3) : Matrix (Fin 3) (Fin 3) ℝ) =
      star (rotationCycle : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  simp only [hinv, coe_rotationCycle, Matrix.star_apply] at h'
  simp at h'

/-- The rotation that permutes the coordinate axes cyclically does not commute with the
half-turn about the first axis. -/
theorem rotationCycle_mul_rotationPi_ne :
    rotationCycle * rotationPi ≠ rotationPi * rotationCycle := by
  intro h
  have h' := congrArg (fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) 1 0) h
  have h1 : ((rotationCycle * rotationPi : SO3) : Matrix (Fin 3) (Fin 3) ℝ) =
      (rotationCycle : Matrix (Fin 3) (Fin 3) ℝ) * (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  have h2 : ((rotationPi * rotationCycle : SO3) : Matrix (Fin 3) (Fin 3) ℝ) =
      (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) * (rotationCycle : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  have h3 : (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1] := rfl
  simp only [h1, h2, h3, coe_rotationCycle, Matrix.mul_apply, Fin.sum_univ_three] at h'
  simp at h'
  norm_num at h'

end InstantonFloer

import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Split Chern–Simons theory of two by two matrices

The form `tr (x y) - tr x tr y` on the two by two matrices is invariant, and the first row and the
second row are isotropic subspaces in duality. So split Chern–Simons theory of this Lie algebra
satisfies the master equation.
-/

noncomputable section

open Matrix

namespace FurtherNotions.BVBFVTests

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The invariant form `tr (x y) - tr x tr y` on the two by two matrices. -/
def rowForm : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (x * y).trace - x.trace * y.trace)
    (fun x y z => by rw [add_mul, trace_add, trace_add]; ring)
    (fun c x y => by simp only [smul_mul, trace_smul, smul_eq_mul]; ring)
    (fun x y z => by rw [mul_add, trace_add, trace_add]; ring)
    (fun c x y => by simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]; ring)

/-- The basis `E₁₁, E₁₂` of the first row with the dual basis `-E₂₂, E₂₁` of the second. -/
def rowBasis : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  .ofEquivFun
    { toFun := fun x => Sum.elim ![x 0 0, x 0 1] ![-x 1 1, x 1 0]
      invFun := fun c => !![c (.inl 0), c (.inl 1); c (.inr 1), -c (.inr 0)]
      map_add' := fun x y => by
        ext (i | i) <;> fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by
        ext (i | i) <;> fin_cases i <;> simp
      left_inv := fun x => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      right_inv := fun c => by
        ext (i | i) <;> fin_cases i <;> simp }

theorem rowForm_apply (x y : Matrix (Fin 2) (Fin 2) ℝ) :
    rowForm x y = (x * y).trace - x.trace * y.trace :=
  rfl

theorem rowForm_comm (x y : Matrix (Fin 2) (Fin 2) ℝ) : rowForm x y = rowForm y x := by
  rw [rowForm_apply, rowForm_apply, trace_mul_comm, mul_comm x.trace]

theorem rowForm_lie (x y z : Matrix (Fin 2) (Fin 2) ℝ) : rowForm ⁅x, y⁆ z = rowForm x ⁅y, z⁆ := by
  simp only [rowForm_apply, Ring.lie_def, trace_sub, sub_mul, mul_sub]
  rw [trace_mul_comm x y, trace_mul_comm y z, mul_assoc x, mul_assoc y x z,
    trace_mul_comm y (x * z), mul_assoc]
  ring

/-- The vectors of the basis. -/
theorem rowBasis_apply (c : Fin 2 ⊕ Fin 2) :
    rowBasis c =
      Sum.elim ![!![1, 0; 0, 0], !![0, 1; 0, 0]] ![!![0, 0; 0, -1], !![0, 0; 1, 0]] c := by
  rw [rowBasis, Module.Basis.coe_ofEquivFun]
  ext i j
  rcases c with c | c <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> simp

open BVBFV Interaction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- **Split Chern–Simons theory of the two by two matrices satisfies the master equation.** -/
theorem satisfiesCME_rowBasis :
    (splitChernSimons (𝔤 := Matrix (Fin 2) (Fin 2) ℝ) M rowForm rowBasis).SatisfiesCME := by
  refine satisfiesCME_splitChernSimons rowForm rowBasis rowForm_comm rowForm_lie ?_ ?_ ?_ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [rowForm_apply, rowBasis_apply, trace_fin_two]

/-- The coefficient of `A⁰ A¹ B₁` is a sixth. -/
theorem coeff_rowBasis :
    (splitChernSimons (𝔤 := Matrix (Fin 2) (Fin 2) ℝ) M rowForm rowBasis).coeff
      (.inl 0, .inl 1, .inr 1) = constantForm 6⁻¹ := by
  refine congrArg constantForm (mul_eq_left₀ (by norm_num) |>.2 ?_)
  simp [rowForm_apply, rowBasis_apply, trace_fin_two, Ring.lie_def]

/-- With the two rows exchanged that coefficient is minus a sixth. -/
theorem coeff_rowBasis_reindex :
    (splitChernSimons (𝔤 := Matrix (Fin 2) (Fin 2) ℝ) M rowForm
      (rowBasis.reindex (Equiv.sumComm _ _))).coeff (.inl 0, .inl 1, .inr 1) =
        constantForm (-6⁻¹) := by
  refine congrArg constantForm ((mul_neg_one _).symm.trans (congrArg _ ?_)).symm
  simp [rowForm_apply, rowBasis_apply, trace_fin_two, Ring.lie_def]

end FurtherNotions.BVBFVTests

end

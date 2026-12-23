/-
The Killing orthonormal basis of `sl_2` and its representations by spin matrices.
-/
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.LieSuper.SlTwoTrace.Spin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Representations of `sl_2` by spin matrices

The spin matrices of dimension two times a square root `c` of `-1 / 2` form a basis of `sl_2`
orthonormal for the Killing form. Every family of dimensions gives a representation, block
diagonal, sending the basis to the spin matrices of those dimensions times `c`.

## Main definitions and results

* `SlTwoTrace.killingScale`, `SlTwoTrace.killingBasis`, `SlTwoTrace.spinRep`
* `SlTwoTrace.killingForm_killingBasis`
* `SlTwoTrace.spinRep_killingBasis`
-/

noncomputable section

open Finset LieAlgebra.SpecialLinear

namespace SlTwoTrace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A square root of `-1 / 2`. -/
def killingScale : ℂ :=
  Complex.I / (Real.sqrt 2 : ℝ)

/-- The Killing scale squares to `-1 / 2`. -/
theorem killingScale_sq : killingScale ^ 2 = -(1 / 2) := by
  rw [killingScale, div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The Killing scale is not zero. -/
theorem killingScale_ne_zero : killingScale ≠ 0 := fun h => by
  have := killingScale_sq
  norm_num [h] at this

/-- The trace of a spin matrix of dimension two vanishes. -/
theorem trace_spinMatrix_two (a : Fin 3) : Matrix.trace (spinMatrix 2 a) = 0 := by
  fin_cases a <;> simp [spinMatrix, Matrix.trace_fin_two, rep, weight]
  ring

/-- The spin matrices of dimension two times the scale, as elements of `sl_2`. -/
def killingVector (a : Fin 3) : sl (Fin 2) ℂ :=
  ⟨killingScale • spinMatrix 2 a,
    show Matrix.trace (killingScale • spinMatrix 2 a) = 0 by
      rw [Matrix.trace_smul, trace_spinMatrix_two, smul_zero]⟩

/-- The vectors are orthonormal for the Killing form. -/
theorem killingForm_killingVector (a b : Fin 3) :
    killingForm ℂ (sl (Fin 2) ℂ) (killingVector a) (killingVector b) =
      if a = b then 1 else 0 := by
  rw [LieAlgebra.Sl2Chevalley.killingForm_eq, LinearMap.smul_apply, LinearMap.smul_apply,
    LieAlgebra.Sl2Chevalley.traceForm_apply]
  have hc := killingScale_sq
  fin_cases a <;> fin_cases b <;> simp [killingVector, spinMatrix, rep, weight] <;>
    grind [Complex.I_mul_I]

/-- **An orthonormal basis for the Killing form:** the spin matrices of dimension two times a
square root of `-1 / 2`. -/
def killingBasis : Module.Basis (Fin 3) ℂ (sl (Fin 2) ℂ) :=
  .ofEquivFun
    { toFun := fun x a => killingForm ℂ (sl (Fin 2) ℂ) x (killingVector a)
      invFun := fun t => ∑ a, t a • killingVector a
      map_add' := fun x y => funext fun a => by simp
      map_smul' := fun r x => funext fun a => by simp
      left_inv := fun x => by
        have htr : x.1 1 1 = -x.1 0 0 := by
          have h : Matrix.trace x.1 = 0 := x.2
          rw [Matrix.trace_fin_two] at h
          linear_combination h
        refine Subtype.ext ?_
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [LieAlgebra.Sl2Chevalley.killingForm_eq, LinearMap.smul_apply,
          LieAlgebra.Sl2Chevalley.traceForm_apply, SetLike.val_smul, killingVector, smul_smul,
          smul_eq_mul]
        have hc := killingScale_sq
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [spinMatrix, Fin.sum_univ_three, rep, weight, htr] <;>
          grind [Complex.I_mul_I]
      right_inv := fun t => funext fun a => by
        simp [killingForm_killingVector] }

/-- The values of the basis. -/
theorem killingBasis_apply (a : Fin 3) : killingBasis a = killingVector a := by
  rw [killingBasis, Module.Basis.coe_ofEquivFun]
  change ∑ j, Function.update (0 : Fin 3 → ℂ) a 1 j • killingVector j = killingVector a
  simp [Function.update_apply]

/-- The basis is orthonormal for the Killing form. -/
theorem killingForm_killingBasis (a b : Fin 3) :
    killingForm ℂ (sl (Fin 2) ℂ) (killingBasis a) (killingBasis b) = if a = b then 1 else 0 := by
  rw [killingBasis_apply, killingBasis_apply, killingForm_killingVector]

/-- The brackets of the basis. -/
theorem lie_killingBasis (a b : Fin 3) :
    ⁅killingBasis a, killingBasis b⁆ =
      killingScale • ∑ e, Jacobi.epsilon ℂ e b a • killingBasis e := by
  refine Subtype.ext ?_
  simp only [killingBasis_apply, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
  change killingScale • spinMatrix 2 a * killingScale • spinMatrix 2 b -
    killingScale • spinMatrix 2 b * killingScale • spinMatrix 2 a = _
  simp only [killingVector, smul_mul_smul_comm, ← smul_sub, spinMatrix_commutator, smul_sum,
    smul_smul]
  exact sum_congr rfl fun e _ => congrArg (· • _) (by ring)

variable {J : Type*} [Fintype J] [DecidableEq J] (n : J → ℕ)

/-- The linear map of the representation. -/
def spinRepLinear : sl (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ ((Σ j, Fin (n j)) → ℂ) :=
  killingBasis.constr ℂ fun a =>
    Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j => killingScale • spinMatrix (n j) a)

/-- **The representation of `sl_2` by spin matrices** of the dimensions `n j`. -/
def spinRep : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ ((Σ j, Fin (n j)) → ℂ) :=
  { spinRepLinear n with
    map_lie' := fun {x y} => by
      let lhs : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ →ₗ[ℂ]
          Module.End ℂ ((Σ j, Fin (n j)) → ℂ) :=
        LinearMap.mk₂ ℂ (fun x y => spinRepLinear n ⁅x, y⁆)
          (fun _ _ _ => by simp [add_lie]) (fun _ _ _ => by simp)
          (fun _ _ _ => by simp [lie_add]) (fun _ _ _ => by simp)
      let rhs : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ →ₗ[ℂ]
          Module.End ℂ ((Σ j, Fin (n j)) → ℂ) :=
        LinearMap.mk₂ ℂ (fun x y => ⁅spinRepLinear n x, spinRepLinear n y⁆)
          (fun _ _ _ => by simp [add_lie])
          (fun _ _ _ => by simp [LieRing.of_associative_ring_bracket, smul_sub])
          (fun _ _ _ => by simp [lie_add])
          (fun _ _ _ => by simp [LieRing.of_associative_ring_bracket, smul_sub])
      refine LinearMap.congr_fun₂ (f := lhs) (g := rhs)
        (killingBasis.ext fun a => killingBasis.ext fun b => ?_) x y
      simp only [lhs, rhs, LinearMap.mk₂_apply, lie_killingBasis, map_smul, map_sum,
        spinRepLinear, Module.Basis.constr_basis, LieRing.of_associative_ring_bracket,
        ← map_mul, ← map_sub, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub]
      simp only [← map_smul, ← map_sum, ← Matrix.blockDiagonal'_smul]
      refine congrArg _ ((congrArg (killingScale • ·)
        (map_sum (Matrix.blockDiagonal'AddMonoidHom (fun j => Fin (n j)) (fun j => Fin (n j)) ℂ)
          (fun e => fun j => Jacobi.epsilon ℂ e b a • killingScale • spinMatrix (n j) e)
          univ).symm).trans ?_)
      rw [Matrix.blockDiagonal'AddMonoidHom_apply, ← Matrix.blockDiagonal'_smul]
      refine congrArg Matrix.blockDiagonal' (funext fun j => ?_)
      simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_mul_smul_comm, ← smul_sub,
        spinMatrix_commutator, smul_sum, smul_smul]
      exact sum_congr rfl fun e _ => congrArg (· • _) (by ring) }

/-- The values of the representation on the basis. -/
theorem spinRep_killingBasis (a : Fin 3) :
    spinRep n (killingBasis a) =
      Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j => killingScale • spinMatrix (n j) a) :=
  killingBasis.constr_basis ℂ _ a

end SlTwoTrace

end

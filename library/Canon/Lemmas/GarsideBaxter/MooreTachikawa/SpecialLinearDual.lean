/-
The dual of the Lie algebra of the special linear groups.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearPrincipal
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The dual of `𝔰𝔩_n` by the trace form

A linear form on the Lie algebra of `SL_n` extends to all matrices, where it is the trace against a
matrix; subtracting a scalar makes this matrix traceless, and then it is unique, as the trace of a
matrix times its adjoint vanishes at zero alone.

## Main results

* `GarsideBaxter.MooreTachikawa.existsUnique_eq_traceDual`: each form is the trace form of one
  traceless matrix.
* `GarsideBaxter.MooreTachikawa.traceDual_comp_adjoint`: the coadjoint action is conjugation.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup
open scoped Matrix ComplexOrder
open SpecialLinearLie (Lie mat mat_injective trace_mat exists_mat_eq)

namespace GarsideBaxter.MooreTachikawa

variable {n : ℕ}

/-- Each linear form on the Lie algebra of `SL_n` is the trace form of one traceless matrix. -/
theorem existsUnique_eq_traceDual (ν : Module.Dual ℂ (Lie n)) :
    ∃! M : Matrix (Fin n) (Fin n) ℂ, M.trace = 0 ∧ ν = traceDual M := by
  have hmat : ∀ (M : Matrix (Fin n) (Fin n) ℂ) ξ, traceDual M ξ = (M * mat ξ).trace :=
    fun _ _ ↦ rfl
  refine existsUnique_of_exists_of_unique ?_ fun M N ⟨hM, hν⟩ ⟨hN, hν'⟩ ↦ ?_
  · obtain ⟨p, hp⟩ := (mat (n := n)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 mat_injective)
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ν (p (Matrix.single j i 1))
    have hA : ν ∘ₗ p = Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ A :=
      Matrix.ext_linearMap ℂ fun i j ↦ LinearMap.ext_ring (by
        simp [A, Matrix.trace_mul_single])
    refine ⟨A - (A.trace / n) • 1, ?_, LinearMap.ext fun ξ ↦ ?_⟩
    · rcases n.eq_zero_or_pos with rfl | hn
      · simp [Matrix.trace]
      · simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hn.ne']
    · rw [hmat, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, trace_mat, smul_zero, sub_zero]
      exact (congrArg ν (DFunLike.congr_fun hp ξ).symm).trans (DFunLike.congr_fun hA (mat ξ))
  · obtain ⟨ξ, hξ⟩ := exists_mat_eq (M := (M - N)ᴴ) (by
      rw [Matrix.trace_conjTranspose, Matrix.trace_sub, hM, hN, sub_zero, star_zero])
    refine sub_eq_zero.1 (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 ?_)
    rw [← hξ, Matrix.sub_mul, Matrix.trace_sub, ← hmat, ← hmat, ← hν, ← hν', sub_self]

/-- A trace form moved by a point is the trace form of the conjugate. -/
theorem traceDual_comp_adjoint (M : Matrix (Fin n) (Fin n) ℂ) (g : (specialLinear n).Point) :
    traceDual M ∘ₗ PointDerivation.adjoint g =
      traceDual ((pointMatrix g).1.adjugate * M * (pointMatrix g).1) := by
  refine LinearMap.ext fun ξ ↦ ?_
  change (M * mat (PointDerivation.adjoint g ξ)).trace =
    ((pointMatrix g).1.adjugate * M * (pointMatrix g).1 * mat ξ).trace
  rw [show mat (PointDerivation.adjoint g ξ) = _ from
    SpecialLinearFunctions.tangentMatrix_adjoint_point g ξ]
  change (M * ((pointMatrix g).1 * mat ξ * (pointMatrix g).1.adjugate)).trace = _
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end GarsideBaxter.MooreTachikawa

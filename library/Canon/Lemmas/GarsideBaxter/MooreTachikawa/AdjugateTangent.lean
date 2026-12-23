/-
Tangent vectors of SLₙ at the entries of the inverse.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The inverse matrix to first order

## Main results

* `GarsideBaxter.MooreTachikawa.toForm_adjugate_generic`: a tangent vector takes minus its
  matrix at the entries of the inverse.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct
open HopfAlgebra.SpecialLinearFunctions (generic tangentMatrix)

namespace GarsideBaxter.MooreTachikawa

variable {n : ℕ}

/-- The counit at an entry of the inverse. -/
theorem counit_adjugate_generic (i j : Fin n) :
    counit (R := ℂ) (A := SpecialLinearFunctions ℂ n) ((generic ℂ n).adjugate i j) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  have h := AlgHom.map_adjugate (Bialgebra.counitAlgHom ℂ (SpecialLinearFunctions ℂ n))
    (generic ℂ n)
  rw [show (Bialgebra.counitAlgHom ℂ (SpecialLinearFunctions ℂ n)).mapMatrix (generic ℂ n) = 1
    from Matrix.ext (SpecialLinearFunctions.counitAlg_entry ℂ n), Matrix.adjugate_one] at h
  exact congrFun (congrFun h i) j

/-- The matrix of a point of `SL₂` has determinant one. -/
theorem det_mapMatrix_generic (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) :
    (g.mapMatrix (generic ℂ 2)).det = 1 := by
  rw [← AlgHom.map_det]
  exact (congrArg g (SpecialLinearFunctions.det_generic ℂ 2)).trans (map_one g)

/-- The comultiplication of an entry of the inverse. -/
theorem comul_adjugate_generic (i l : Fin 2) :
    comul (R := ℂ) (A := SpecialLinearFunctions ℂ 2)
        ((generic ℂ 2).adjugate i l) =
      ∑ k, (generic ℂ 2).adjugate k l ⊗ₜ
        (generic ℂ 2).adjugate i k := by
  have hc : ∀ a b, comul (R := ℂ) (SpecialLinearFunctions.entry ℂ 2 a b) =
      ∑ c, SpecialLinearFunctions.entry ℂ 2 a c ⊗ₜ[ℂ] SpecialLinearFunctions.entry ℂ 2 c b :=
    SpecialLinearFunctions.comulAlg_entry ℂ 2
  fin_cases i <;> fin_cases l <;>
    simp [Matrix.adjugate_fin_two, generic, Fin.sum_univ_two, map_neg, hc,
      neg_tmul, tmul_neg] <;> abel

/-- A tangent vector at an entry of the inverse. -/
theorem toForm_adjugate_generic (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n))
    (i j : Fin n) :
    PointDerivation.toForm ℂ _ ξ ((generic ℂ n).adjugate i j) = -tangentMatrix ξ i j := by
  have hgen : ∀ a b, counit (R := ℂ) (generic ℂ n a b) = (1 : Matrix (Fin n) (Fin n) ℂ) a b :=
    SpecialLinearFunctions.counitAlg_entry ℂ n
  have h : ∑ k,
      PointDerivation.toForm ℂ _ ξ ((generic ℂ n).adjugate i k * generic ℂ n k j) = 0 := by
    rw [← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, SpecialLinearFunctions.det_generic,
      one_smul, Matrix.one_apply]
    split_ifs
    · exact PointDerivation.toForm_one ξ
    · exact map_zero _
  simp only [PointDerivation.toForm_mul, counit_adjugate_generic, hgen, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact eq_neg_of_add_eq_zero_right h

end GarsideBaxter.MooreTachikawa

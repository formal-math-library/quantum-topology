/-
The matrices of the points of the special linear groups.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Points of `SL_n` as matrices

A point is read as its matrix, and translations act on the entries by this matrix.

## Main definitions

* `GarsideBaxter.MooreTachikawa.pointMatrix g`: the matrix of a point.

## Main results

* `GarsideBaxter.MooreTachikawa.leftShift_entryFunction`,
  `GarsideBaxter.MooreTachikawa.rightShift_entryFunction`: the translates of an entry.
-/

noncomputable section

open TensorProduct Matrix HopfAlgebra ComplexAlgebraicGroup
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa

variable {n : ℕ}

/-- The matrix of a point. -/
def pointMatrix (g : SpecialLinearFunctions ℂ n →ₐ[ℂ] ℂ) : SpecialLinearGroup (Fin n) ℂ :=
  ⟨g.mapMatrix (generic ℂ n), by
    rw [← AlgHom.map_det]
    exact (congrArg g (SpecialLinearFunctions.det_generic ℂ n)).trans (map_one g)⟩

/-- The matrix of a point with given entries. -/
theorem pointMatrix_lift (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det = 1) :
    (pointMatrix (SpecialLinearFunctions.lift γ hγ)).1 = γ :=
  Matrix.ext fun i j ↦ SpecialLinearFunctions.lift_entry γ hγ i j

/-- A point is determined by its matrix. -/
theorem pointMatrix_injective :
    Function.Injective (pointMatrix : (specialLinear n).Point → SpecialLinearGroup (Fin n) ℂ) :=
  fun _ _ h ↦ SpecialLinearFunctions.algHom_ext fun i j ↦
    congrFun (congrFun (congrArg Subtype.val h) i) j

/-- The matrix of an inverse point. -/
theorem pointMatrix_pointInv (g : (specialLinear n).Point) :
    (pointMatrix (pointInv g : (specialLinear n).Point)).1 = (pointMatrix g).1.adjugate :=
  (Matrix.ext fun i j ↦
    congrArg g (SpecialLinearFunctions.antipodeAlg_entry ℂ n i j)).trans
    (AlgHom.map_adjugate (g : SpecialLinearFunctions ℂ n →ₐ[ℂ] ℂ) (generic ℂ n))

/-- A left translate of an entry. -/
theorem leftShift_entryFunction (g : (specialLinear n).Point) (i j : Fin n) :
    leftShift g (entryFunction n i j) = ∑ k, (pointMatrix g).1 i k • entryFunction n k j := by
  suffices ∀ g : SpecialLinearFunctions ℂ n →ₐ[ℂ] ℂ, leftShift g (entry ℂ n i j) =
      ∑ k, g (entry ℂ n i k) • entry ℂ n k j from this g
  intro g
  change (Algebra.TensorProduct.lid ℂ (SpecialLinearFunctions ℂ n))
    (Algebra.TensorProduct.map g (AlgHom.id ℂ _)
      (SpecialLinearFunctions.comulAlg ℂ n (entry ℂ n i j))) = _
  simp [SpecialLinearFunctions.comulAlg_entry]

/-- A right translate of an entry. -/
theorem rightShift_entryFunction (g : (specialLinear n).Point) (i j : Fin n) :
    rightShift g (entryFunction n i j) = ∑ k, (pointMatrix g).1 k j • entryFunction n i k := by
  suffices ∀ g : SpecialLinearFunctions ℂ n →ₐ[ℂ] ℂ, rightShift g (entry ℂ n i j) =
      ∑ k, g (entry ℂ n k j) • entry ℂ n i k from this g
  intro g
  change (Algebra.TensorProduct.rid ℂ ℂ (SpecialLinearFunctions ℂ n))
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) g
      (SpecialLinearFunctions.comulAlg ℂ n (entry ℂ n i j))) = _
  simp [SpecialLinearFunctions.comulAlg_entry]

end GarsideBaxter.MooreTachikawa

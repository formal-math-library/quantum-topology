/-
Moves of handles and quadratic words in the proofs on mapping class groups.
-/
import Canon.Lemmas.StableMappingClass.Generation.Diagram
import Canon.Published3.GroupTheory.NielsenMove
import Canon.Published3.GroupTheory.OrientableQuadraticWord

/-!
# Words of surfaces in the proofs on mapping class groups

The proofs that twists generate the mapping class groups act on a handle, a pair `(a, b)` of
elements of a group, by `(a b, b)` and `(a, b a)` and by the inverses of these moves.  They are
elementary Nielsen transformations of the pair.  The quadratic words of the proofs are the
orientable quadratic words.

## Main results

* `Published3.Links.SurfaceWords.moveB_eq`, `Published3.Links.SurfaceWords.moveBInv_eq`,
  `Published3.Links.SurfaceWords.moveA_eq`, `Published3.Links.SurfaceWords.moveAInv_eq`: the moves
  of a handle are Nielsen transformations.
* `Published3.Links.SurfaceWords.quadratic_iff`: the two kinds of quadratic words agree.
-/

open StableMappingClass

noncomputable section

namespace Published3.Links.SurfaceWords

section Moves

variable {G : Type*} [Group G] (h : G × G)

/-- The move `(a, b) ↦ (a b, b)` multiplies the first entry by the second. -/
theorem moveB_eq : (finTwoArrowEquiv G).symm (Generation.moveB h) =
    nielsenMove (zero_ne_one : (0 : Fin 2) ≠ 1) ((finTwoArrowEquiv G).symm h) := by
  ext i
  fin_cases i <;> simp [nielsenMove, Generation.moveB]

/-- The move `(a, b) ↦ (a b⁻¹, b)` is the inverse of the one that multiplies the first entry by the
second. -/
theorem moveBInv_eq : (finTwoArrowEquiv G).symm (Generation.moveBInv h) =
    (nielsenMove (zero_ne_one : (0 : Fin 2) ≠ 1)).symm ((finTwoArrowEquiv G).symm h) := by
  ext i
  fin_cases i <;> simp [nielsenMove, Generation.moveBInv]

/-- The move `(a, b) ↦ (a, b a)` multiplies the second entry by the first. -/
theorem moveAInv_eq : (finTwoArrowEquiv G).symm (Generation.moveAInv h) =
    nielsenMove (one_ne_zero : (1 : Fin 2) ≠ 0) ((finTwoArrowEquiv G).symm h) := by
  ext i
  fin_cases i <;> simp [nielsenMove, Generation.moveAInv]

/-- The move `(a, b) ↦ (a, b a⁻¹)` is the inverse of the one that multiplies the second entry by the
first. -/
theorem moveA_eq : (finTwoArrowEquiv G).symm (Generation.moveA h) =
    (nielsenMove (one_ne_zero : (1 : Fin 2) ≠ 0)).symm ((finTwoArrowEquiv G).symm h) := by
  ext i
  fin_cases i <;> simp [nielsenMove, Generation.moveA]

end Moves

/-- The quadratic words of the proofs are the orientable quadratic words. -/
theorem quadratic_iff {ι : Type*} {w : List (ι × Bool)} :
    Generation.Quadratic w ↔ IsOrientableQuadratic w :=
  Iff.rfl

end Published3.Links.SurfaceWords

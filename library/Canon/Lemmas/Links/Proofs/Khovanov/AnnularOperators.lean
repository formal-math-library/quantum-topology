import Canon.Khovanov.CurrentAlgebraAction
import Canon.Lemmas.Khovanov.AnnularPlanarEquiv
import Canon.Published.Khovanov.Shifts

/-!
# The degree shift and the operators of the sutured annular complex

The exterior current algebra of `sl₂(ℂ)` acts on the sutured annular chains of a diagram by
`KhovanovB.currentOperator`. The three operators `KhovanovB.annularTriple` are those of `f ⊗ 1`,
`e ⊗ 1` and `f ⊗ ω`, written down over any commutative ring.

## Main results

* `Published.Links.AnnularKhovanov.degreeShift_eq`: the two shifts of the quantum degree are equal.
* `Published.Links.AnnularKhovanov.annularTriple_eq_currentOperator`: over the complex numbers the
  three operators are values of `KhovanovB.currentOperator`.
* `Published.Links.AnnularKhovanov.existsUnique_matrix`: over every commutative ring they are given
  by the integral matrices of these values.
-/

open Diagram KhovanovB

universe u

namespace Published.Links.AnnularKhovanov

/-- **The degree shifts agree.** The shift `KhovanovB.degreeShift` of the degree of the chains of an
oriented diagram is `Published.Khovanov.degreeShift`, the number of positive crossings minus twice
the number of negative crossings. -/
theorem degreeShift_eq (D : PD) (o : D.Orientation) :
    KhovanovB.degreeShift D o = Published.Khovanov.degreeShift D o :=
  rfl

/-- The elements `f ⊗ 1`, `e ⊗ 1` and `f ⊗ ω` of the exterior current algebra of `sl₂(ℂ)`. -/
noncomputable def currentElement : Fin 3 → ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ×
    ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  ![(LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1, 0),
    (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1, 0),
    (0, LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1)]

/-- **The three operators are those of the current algebra.** Over the complex numbers the operators
`KhovanovB.annularTriple` on the sutured annular chains are the operators
`KhovanovB.currentOperator` of `f ⊗ 1`, `e ⊗ 1` and `f ⊗ ω`. -/
theorem annularTriple_eq_currentOperator (A : AnnularPD) (j : Fin 3) :
    annularTriple ℂ A j = currentOperator A (currentElement j) := by
  have hf : (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)).1 =
      !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have he : (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)).1 =
      !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  fin_cases j
  · simp [annularTriple, currentElement, currentOperator, slMatrix, hf]
  · simp [annularTriple, currentElement, currentOperator, slMatrix, he]
  · simp [annularTriple, currentElement, currentOperator, slEntry, slMatrix, hf, lowerOperator]

/-- Over every commutative ring the operators `KhovanovB.annularTriple` have the matrices that they
have over the integers. -/
theorem annularTriple_eq_vecMulLinear (R : Type u) [CommRing R] (A : AnnularPD) (j : Fin 3) :
    annularTriple R A j = ((Matrix.of fun x y => annularTriple ℤ A j (Pi.single x 1) y).map
      (Int.cast : ℤ → R)).vecMulLinear := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring <| funext fun y => ?_
  have hev : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, evenMatrix R A (M.map Int.cast) x y =
      ((evenMatrix ℤ A M x y : ℤ) : R) := fun M => by
    simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_
    rw [circleEntry, circleEntry]
    split_ifs <;> simp
  have hf : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R) =
      !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have he : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R) =
      !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  fin_cases j
  · simp [annularTriple, evenOperator, ← hev, hf]
  · simp [annularTriple, evenOperator, ← hev, he]
  · simp [annularTriple, kComponent]

/-- **The three operators over any commutative ring.** The operator `KhovanovB.currentOperator` of
each of `f ⊗ 1`, `e ⊗ 1` and `f ⊗ ω` has an integral matrix, and over every commutative ring the
operator `KhovanovB.annularTriple` with the same index is given by this matrix. -/
theorem existsUnique_matrix (A : AnnularPD) (j : Fin 3) :
    ∃! M : Matrix (EnhancedState A.toPD) (EnhancedState A.toPD) ℤ,
      currentOperator A (currentElement j) = (M.map (Int.cast : ℤ → ℂ)).vecMulLinear ∧
        ∀ (R : Type u) [CommRing R],
          annularTriple R A j = (M.map (Int.cast : ℤ → R)).vecMulLinear := by
  refine ⟨_, ⟨?_, fun R _ => annularTriple_eq_vecMulLinear R A j⟩, fun M hM => ?_⟩
  · rw [← annularTriple_eq_currentOperator, annularTriple_eq_vecMulLinear]
  · have h := hM.1
    rw [← annularTriple_eq_currentOperator, annularTriple_eq_vecMulLinear] at h
    exact (Matrix.map_injective (Int.cast_injective (α := ℂ))
      (Matrix.toLinearMapRight'.injective h)).symm

end Published.Links.AnnularKhovanov

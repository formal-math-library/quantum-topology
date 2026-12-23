/-
The one-loop invariant of the fundamental shadow link of one block.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.Lemmas.KnotResurgence.OctahedralExampleCusps
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The value of one block cut into eight tetrahedra

The gluing equations of the eight edges, three of them replaced by loops on the three cusps, have
a determinant that an elimination over the Gaussian integers finds.  With the shapes `(1 + i) / 2`
of the regular octahedra the one-loop invariant is `32 i`.

## Main results

* `FurtherTheory.OneBlock.edgeEquiv`: the eight edges.
* `FurtherTheory.OneBlock.oneLoopInvariant_eq`: the one-loop invariant.
-/

noncomputable section

open Finset Matrix
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.IndexExamples
open FundamentalShadowLink.OneBlock

namespace FurtherTheory.OneBlock

/-- The number of the edge of the triangulation at an edge of a tetrahedron. -/
@[reducible] def edgeNumber (x : (Bool × Fin 4) × TetEdge) : Fin 8 :=
  ((if x.1.1 then
      ![![1, 0, 7, 3, 4, 4], ![0, 0, 7, 5, 4, 6], ![0, 1, 7, 3, 6, 6], ![1, 1, 7, 5, 6, 4]]
    else
      ![![0, 1, 2, 3, 4, 4], ![0, 0, 2, 5, 6, 4], ![1, 0, 2, 3, 6, 6], ![1, 1, 2, 5, 4, 6]]) :
    Fin 4 → Fin 6 → Fin 8) x.1.2 (edgeCode x.2)

/-- The number of gluings to the chosen representative of the edge. -/
@[reducible] def edgeRank (x : (Bool × Fin 4) × TetEdge) : ℕ :=
  ((if x.1.1 then
      ![![3, 3, 0, 1, 4, 1], ![2, 3, 1, 1, 2, 3], ![4, 4, 2, 2, 2, 3], ![3, 2, 1, 2, 4, 3]]
    else
      ![![0, 0, 0, 0, 0, 3], ![2, 1, 1, 0, 0, 1], ![1, 1, 2, 1, 2, 1], ![1, 2, 1, 1, 2, 1]]) :
    Fin 4 → Fin 6 → ℕ) x.1.2 (edgeCode x.2)

/-- The chosen representatives of the eight edges. -/
@[reducible] def edgeRoot : Fin 8 → (Bool × Fin 4) × TetEdge :=
  ![((false, 0), ⟨{0, 1}, rfl⟩), ((false, 0), ⟨{0, 2}, rfl⟩), ((false, 0), ⟨{0, 3}, rfl⟩),
    ((false, 0), ⟨{1, 2}, rfl⟩), ((false, 0), ⟨{1, 3}, rfl⟩), ((false, 1), ⟨{1, 2}, rfl⟩),
    ((false, 1), ⟨{1, 3}, rfl⟩), ((true, 0), ⟨{0, 3}, rfl⟩)]

/-- The triangulation has eight edges. -/
def edgeEquiv : triangulation.Edge ≃ Fin 8 :=
  quotEquiv edgeNumber (by unfold GluedTetrahedra.EdgeStep; decide +kernel) edgeRoot edgeRank
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The numbers of the tetrahedra. -/
@[reducible] def tetEquiv : Bool × Fin 4 ≃ Fin 8 where
  toFun t := if t.1 then ![4, 5, 6, 7] t.2 else ![0, 1, 2, 3] t.2
  invFun i := (![false, false, false, false, true, true, true, true] i, ![0, 1, 2, 3, 0, 1, 2, 3] i)
  left_inv := by decide
  right_inv := by decide

/-- The edges listed by the tetrahedra. -/
def edgeRows : triangulation.Tet ≃ triangulation.Edge :=
  tetEquiv.trans edgeEquiv.symm

/-- The rows that the three loops replace. -/
def loopRows : Fin 3 ↪ triangulation.Tet :=
  ⟨![(false, 0), (false, 2), (false, 3)], by decide⟩

/-- The incidence numbers of the edges with the tetrahedra, except in three rows those of the
loops. -/
@[reducible] def gluingTable : Fin 3 → Fin 8 → Fin 8 → ℤ :=
  ![![![0, 0, 0, 1, 0, 0, 0, -1], ![0, 0, 1, 1, 1, 0, 0, 1], ![0, 0, 0, 0, 1, -1, 0, 0],
      ![0, 0, -1, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, -1, 0, 0], ![1, 0, 0, 1, 0, 0, 1, 1], ![1, -1, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0]],
    ![![-1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 1]]]

/-- The incidence numbers of the edges. -/
theorem edgeCount_eq (i : Fin 8) (t : Bool × Fin 4) (j : Fin 3) :
    triangulation.edgeCount (edgeEquiv.symm i) t j =
      #{s : TetEdge | edgeNumber (t, s) = i ∧ s.parameterIndex = j} := by
  classical
  rw [edgeCount]
  refine congrArg Finset.card (Finset.filter_congr fun s _ => and_congr_left fun _ => ?_)
  rw [Equiv.eq_symm_apply]
  rfl

/-- The corners cut off by a loop, with decidable conditions. -/
theorem cornerCount_eq (L : triangulation.CuspLoop) (t : Bool × Fin 4) (j : Fin 3) :
    L.cornerCount t j = ∑ i, if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
      then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0 := by
  unfold CuspLoop.cornerCount
  exact Finset.sum_congr rfl fun i _ => by congr

/-- The exponents in the gluing equations of the edges and the loops. -/
theorem gluingMatrix_eq (j : Fin 3) (i t : Bool × Fin 4) :
    triangulation.gluingMatrix edgeRows loopRows cuspCurve j i t =
      gluingTable j (tetEquiv i) (tetEquiv t) := by
  by_cases hi : ∃ k, loopRows k = i
  · obtain ⟨k, rfl⟩ := hi
    show Function.extend loopRows (fun k t => (cuspCurve k).cornerCount t j) _ (loopRows k) t = _
    rw [loopRows.injective.extend_apply, cornerCount_eq]
    revert j k t
    decide +kernel
  · show Function.extend loopRows _
      (fun i t => (triangulation.edgeCount (edgeRows i) t j : ℤ)) i t = _
    rw [Function.extend_apply' _ _ _ hi]
    show (triangulation.edgeCount (edgeEquiv.symm (tetEquiv i)) t j : ℤ) = _
    rw [edgeCount_eq]
    revert j i t
    decide +kernel

/-- The matrix of the one-loop invariant at the shapes `(1 + i) / 2`. -/
@[reducible] def shapeTable : Matrix (Fin 8) (Fin 8) GaussianInt := fun i t =>
  ⟨gluingTable 2 i t - gluingTable 1 i t, gluingTable 0 i t - gluingTable 2 i t⟩

/-- The row operations that clear its columns. -/
@[reducible] def rowOperations : Matrix (Fin 8) (Fin 8) GaussianInt :=
  ![![⟨-1, 0⟩, 0, 0, 0, 0, 0, 0, 0],
    ![⟨1, 0⟩, ⟨-1, 1⟩, 0, 0, 0, 0, 0, 0],
    ![⟨-1, 0⟩, ⟨2, -1⟩, ⟨-1, 0⟩, 0, 0, 0, 0, 0],
    ![⟨-1, 1⟩, ⟨-2, 1⟩, ⟨0, -2⟩, ⟨-2, 1⟩, 0, 0, 0, 0],
    ![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, 0, 0, 0],
    ![⟨-1, -2⟩, ⟨1, 0⟩, ⟨2, -2⟩, ⟨1, 0⟩, ⟨-1, 2⟩, ⟨-2, 0⟩, 0, 0],
    ![⟨0, -1⟩, ⟨2, 1⟩, ⟨-2, -2⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 0⟩, 0],
    ![⟨1, -1⟩, ⟨0, 2⟩, ⟨2, -2⟩, ⟨1, 1⟩, ⟨-2, 1⟩, ⟨-2, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩]]

/-- Its determinant. -/
theorem det_shapeTable : shapeTable.det = ⟨0, 256⟩ := by
  have hlow : rowOperations.BlockTriangular OrderDual.toDual := by
    have h : ∀ i j : Fin 8, i < j → rowOperations i j = 0 := by decide +kernel
    exact fun i j hij => h i j hij
  have hup : (rowOperations * shapeTable).BlockTriangular id := by
    have h : ∀ i j : Fin 8, j < i → (rowOperations * shapeTable) i j = 0 := by decide +kernel
    exact fun i j hij => h i j hij
  have h := det_mul rowOperations shapeTable
  rw [det_of_isUpperTriangular hup, det_of_isLowerTriangular _ hlow] at h
  have h₁ : ∏ i, rowOperations i i = ⟨-8, -16⟩ := by decide +kernel
  have h₂ : ∏ i, (rowOperations * shapeTable) i i = ⟨-8, -16⟩ * ⟨0, 256⟩ := by decide +kernel
  rw [h₁, h₂] at h
  exact (mul_left_cancel₀ (by decide) h).symm

/-- A combinatorial flattening of the edges. -/
@[reducible] def flattening (t : Bool × Fin 4) : Fin 3 → ℤ :=
  ![![1, 0, 0], ![1, 0, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 1, 0],
    ![0, 1, 0]] (tetEquiv t)

theorem sum_flattening (t : Bool × Fin 4) : ∑ j, flattening t j = 1 := by
  revert t
  decide +kernel

theorem sum_edgeCount_flattening (e : triangulation.Edge) :
    ∑ t, ∑ j, (triangulation.edgeCount e t j : ℤ) * flattening t j = 2 := by
  obtain ⟨i, rfl⟩ := edgeEquiv.symm.surjective e
  simp only [edgeCount_eq]
  revert i
  decide +kernel

/-- **The one-loop invariant of one block** along the three loops is `32 i`. -/
theorem oneLoopInvariant_eq :
    triangulation.oneLoopInvariant edgeRows loopRows cuspCurve (fun _ => (1 + Complex.I) / 2)
      flattening = 32 * Complex.I := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hz : ((1 + Complex.I) / 2)⁻¹ = 1 - Complex.I :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hI / 2)
  have hz' : 1 - 1 / ((1 + Complex.I) / 2) = Complex.I := by
    rw [one_div, hz]
    ring
  have hM : (triangulation.gluingMatrix edgeRows loopRows cuspCurve 2 -
        triangulation.gluingMatrix edgeRows loopRows cuspCurve 1).map (Int.cast : ℤ → ℂ) *
          diagonal (fun _ => 1 - Complex.I) +
      (triangulation.gluingMatrix edgeRows loopRows cuspCurve 0 -
        triangulation.gluingMatrix edgeRows loopRows cuspCurve 1).map (Int.cast : ℤ → ℂ) *
          diagonal (fun _ => Complex.I) =
      (GaussianInt.toComplex.mapMatrix shapeTable).submatrix tetEquiv tetEquiv := by
    ext i t
    simp only [Matrix.add_apply, mul_diagonal, map_apply, Matrix.sub_apply, gluingMatrix_eq,
      submatrix_apply, RingHom.mapMatrix_apply, GaussianInt.toComplex_def, Int.cast_sub]
    ring
  have hf : ∏ t, ((1 + Complex.I) / 2) ^ flattening t 2 * Complex.I ^ (-flattening t 0) =
      1 / 4 := by
    rw [← tetEquiv.symm.prod_comp, Fin.prod_univ_eight]
    change (_ ^ (0 : ℤ) * _ ^ (-1 : ℤ)) * (_ ^ (0 : ℤ) * _ ^ (-1 : ℤ)) *
      (_ ^ (1 : ℤ) * _ ^ (-0 : ℤ)) * (_ ^ (1 : ℤ) * _ ^ (-0 : ℤ)) *
      (_ ^ (1 : ℤ) * _ ^ (-0 : ℤ)) * (_ ^ (1 : ℤ) * _ ^ (-0 : ℤ)) *
      (_ ^ (0 : ℤ) * _ ^ (-0 : ℤ)) * (_ ^ (0 : ℤ) * _ ^ (-0 : ℤ)) = _
    simp only [neg_zero, zpow_zero, zpow_one, zpow_neg_one, Complex.inv_I, one_mul, mul_one]
    linear_combination
      (Complex.I ^ 4 + 4 * Complex.I ^ 3 + 5 * Complex.I ^ 2 - 4) / 16 * hI
  simp only [oneLoopInvariant, hz, hz', hf]
  rw [show (fun a b => Classical.propDecidable (a = b) : DecidableEq (Bool × Fin 4)) =
    instDecidableEqProd from Subsingleton.elim _ _]
  rw [hM, det_submatrix_equiv_self, ← RingHom.map_det, det_shapeTable, GaussianInt.toComplex_def]
  push_cast
  ring

end FurtherTheory.OneBlock

end

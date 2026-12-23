/-
The cells of the pants times a polygon with coefficients in a representation, and their projection.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Wedge
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The cells of the pants times the circle

The product of the cells of the pants with a polygon of `m + 1` nodes, for a representation in
which the fibre is trivial, and its projection to the product of the wedge with a circle with one
node.

* `Gauge.SeifertTorsion.productBoundaryOne`, `Gauge.SeifertTorsion.productBoundaryTwo`,
  `Gauge.SeifertTorsion.productBoundaryThree`: the boundary matrices.
* `Gauge.SeifertTorsion.productProjectionZero`, `Gauge.SeifertTorsion.productProjectionOne`,
  `Gauge.SeifertTorsion.productProjectionTwo`: the projection, a chain map.
-/

open Matrix

namespace Gauge.SeifertTorsion

variable {A : Type*} [Ring A] {n m : ℕ}

/-- The cells of dimension `1` of the product. -/
abbrev ProductEdge (n m : ℕ) : Type :=
  (PantsEdge n × Fin (m + 1)) ⊕ (PantsNode n × Fin (m + 1))

/-- The cells of dimension `2` of the product. -/
abbrev ProductFace (n m : ℕ) : Type :=
  (PantsFace × Fin (m + 1)) ⊕ (PantsEdge n × Fin (m + 1))

/-- The boundary of the edges of the product. -/
def productBoundaryOne (P : Fin 3 → A) (mid : Fin (n + 1)) (m : ℕ) :
    Matrix (PantsNode n × Fin (m + 1)) (ProductEdge n m) A :=
  fromCols (tensorMatrix (pantsEdgeBoundary P mid) (1 : Matrix _ _ ℤ))
    (tensorMatrix (1 : Matrix _ _ A) (polygonBoundary m))

/-- The boundary of the faces of the product. -/
def productBoundaryTwo (P : Fin 3 → A) (mid : Fin (n + 1)) (m : ℕ) :
    Matrix (ProductEdge n m) (ProductFace n m) A :=
  fromBlocks (tensorMatrix (pantsFaceBoundary P mid) (1 : Matrix _ _ ℤ))
    (-tensorMatrix (1 : Matrix _ _ A) (polygonBoundary m)) 0
    (tensorMatrix (pantsEdgeBoundary P mid) (1 : Matrix _ _ ℤ))

/-- The boundary of the prisms of the product. -/
def productBoundaryThree (P : Fin 3 → A) (mid : Fin (n + 1)) (m : ℕ) :
    Matrix (ProductFace n m) (PantsFace × Fin (m + 1)) A :=
  fromRows (tensorMatrix (1 : Matrix _ _ A) (polygonBoundary m))
    (tensorMatrix (pantsFaceBoundary P mid) (1 : Matrix _ _ ℤ))

variable {P : Fin 3 → A} {mid : Fin (n + 1)}

/-- The first two boundaries compose to zero. -/
theorem productBoundaryOne_mul_two (hP : P 2 * (P 1 * P 0) = 1) (hmid : mid ≠ 0) :
    productBoundaryOne P mid m * productBoundaryTwo P mid m = 0 := by
  rw [productBoundaryOne, productBoundaryTwo, fromCols_mul_fromBlocks]
  simp [tensorMatrix_mul, pantsEdgeBoundary_mul_faceBoundary hP hmid]

/-- The last two boundaries compose to zero. -/
theorem productBoundaryTwo_mul_three (hP : P 2 * (P 1 * P 0) = 1) (hmid : mid ≠ 0) :
    productBoundaryTwo P mid m * productBoundaryThree P mid m = 0 := by
  rw [productBoundaryTwo, productBoundaryThree, fromBlocks_mul_fromRows]
  simp [tensorMatrix_mul, pantsEdgeBoundary_mul_faceBoundary hP hmid, Matrix.neg_mul]

/-- The projection of the nodes. -/
def productProjectionZero : Matrix (Unit × Unit) (PantsNode n × Fin (m + 1)) A :=
  tensorMatrix wedgeNode (polygonNode m)

/-- The projection of the edges. -/
def productProjectionOne (P : Fin 3 → A) :
    Matrix ((Fin 2 × Unit) ⊕ (Unit × Unit)) (ProductEdge n m) A :=
  fromBlocks (tensorMatrix (wedgeEdge P) (polygonNode m)) 0 0
    (tensorMatrix wedgeNode (polygonEdge m))

/-- The projection of the faces: to the two tori. -/
def productProjectionTwo (P : Fin 3 → A) : Matrix (Fin 2 × Unit) (ProductFace n m) A :=
  fromCols 0 (tensorMatrix (wedgeEdge P) (polygonEdge m))

/-- The boundary of the edges of the wedge times the circle. -/
def wedgeCircleBoundaryOne (P : Fin 3 → A) :
    Matrix (Unit × Unit) ((Fin 2 × Unit) ⊕ (Unit × Unit)) A :=
  fromCols (tensorMatrix (wedgeBoundary P) (1 : Matrix Unit Unit ℤ)) 0

/-- The boundary of the two tori. -/
def wedgeCircleBoundaryTwo (P : Fin 3 → A) :
    Matrix ((Fin 2 × Unit) ⊕ (Unit × Unit)) (Fin 2 × Unit) A :=
  fromRows 0 (tensorMatrix (wedgeBoundary P) (1 : Matrix Unit Unit ℤ))

/-- The projection commutes with the boundary of the edges. -/
theorem productProjectionZero_mul_boundary (hP : P 1 * P 0 * P 2 = 1) :
    productProjectionZero * productBoundaryOne P mid m =
      wedgeCircleBoundaryOne P * productProjectionOne P := by
  rw [productProjectionZero, productBoundaryOne, wedgeCircleBoundaryOne, productProjectionOne,
    mul_fromCols, fromCols_mul_fromBlocks]
  simp [tensorMatrix_mul, wedgeNode_mul_edgeBoundary hP, polygonNode_mul_boundary]

/-- The projection commutes with the boundary of the faces. -/
theorem productProjectionOne_mul_boundary (hP : P 1 * P 0 * P 2 = 1)
    (hP' : P 2 * (P 1 * P 0) = 1) (hmid : mid ≠ 0) :
    productProjectionOne P * productBoundaryTwo P mid m =
      wedgeCircleBoundaryTwo P * productProjectionTwo P := by
  rw [productProjectionOne, productBoundaryTwo, wedgeCircleBoundaryTwo, productProjectionTwo,
    fromBlocks_multiply, fromRows_mul_fromCols]
  simp [tensorMatrix_mul, wedgeEdge_mul_faceBoundary hP' hmid, wedgeNode_mul_edgeBoundary hP,
    polygonNode_mul_boundary, Matrix.mul_neg]

/-- The prisms go to zero. -/
theorem productProjectionTwo_mul_boundary (hP' : P 2 * (P 1 * P 0) = 1) (hmid : mid ≠ 0) :
    productProjectionTwo (n := n) (m := m) P * productBoundaryThree P mid m = 0 := by
  rw [productProjectionTwo, productBoundaryThree, fromCols_mul_fromRows]
  simp [tensorMatrix_mul, wedgeEdge_mul_faceBoundary hP' hmid]

end Gauge.SeifertTorsion

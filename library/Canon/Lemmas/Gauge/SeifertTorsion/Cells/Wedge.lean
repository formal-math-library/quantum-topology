/-
The projections of the cells of the pants and of a polygon to a wedge of two circles and a circle.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Pants
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Projections to the wedge and to the circle

The pants retract on two circles and a polygon on a circle with one node.  On chains this sends
every node to the node, the arc `0` of the circle `i` to the Fox derivative `loopColumn P i` of
that loop and every other cell to zero; the tensor product of such matrices with integral ones is
`Gauge.SeifertTorsion.tensorMatrix`.

* `Gauge.SeifertTorsion.wedgeNode`, `Gauge.SeifertTorsion.wedgeEdge`: the projection of the pants.
* `Gauge.SeifertTorsion.polygonBoundary`, `Gauge.SeifertTorsion.polygonEdge`: the polygon and its
  projection.
* `Gauge.SeifertTorsion.tensorMatrix_mul`: products of tensor products.
-/

open Matrix

namespace Gauge.SeifertTorsion

variable {A : Type*} [Ring A]

/-- The boundary of the two loops of the wedge. -/
def wedgeBoundary (P : Fin 3 → A) : Matrix Unit (Fin 2) A :=
  of fun _ j => ![P 0 - 1, P 1 - 1] j

/-- The Fox derivatives of the three boundary loops in the wedge. -/
def loopColumn (P : Fin 3 → A) : Fin 3 → Fin 2 → A := ![![1, 0], ![0, 1], ![-P 2, -(P 0 * P 2)]]

variable {n : ℕ}

/-- The nodes of the pants go to the node. -/
def wedgeNode : Matrix Unit (PantsNode n) A :=
  of fun _ _ => 1

/-- The arc `0` of each circle goes to its loop, the other edges to zero. -/
def wedgeEdge (P : Fin 3 → A) : Matrix (Fin 2) (PantsEdge n) A :=
  of fun j e => match e with
    | .inl (i, k) => if k = 0 then loopColumn P i j else 0
    | .inr _ => 0

/-- The boundary of the edges from `k` to `k + 1` of a polygon with `n + 1` nodes. -/
def polygonBoundary (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  of fun x k => (if x = k + 1 then 1 else 0) - if x = k then 1 else 0

/-- The nodes of the polygon go to the node. -/
def polygonNode (n : ℕ) : Matrix Unit (Fin (n + 1)) ℤ :=
  of fun _ _ => 1

/-- The last edge of the polygon goes to the loop, the others to zero. -/
def polygonEdge (n : ℕ) : Matrix Unit (Fin (n + 1)) ℤ :=
  of fun _ k => if k = Fin.last n then 1 else 0

/-- The loop of each boundary circle goes around it once. -/
theorem wedgeBoundary_mul_loopColumn {P : Fin 3 → A} (hP : P 1 * P 0 * P 2 = 1) (i : Fin 3) :
    ∑ j, wedgeBoundary P () j * loopColumn P i j = P i - 1 := by
  rw [Fin.sum_univ_two]
  fin_cases i
  · show (P 0 - 1) * 1 + (P 1 - 1) * 0 = P 0 - 1
    simp
  · show (P 0 - 1) * 0 + (P 1 - 1) * 1 = P 1 - 1
    simp
  · show (P 0 - 1) * -P 2 + (P 1 - 1) * -(P 0 * P 2) = P 2 - 1
    simp [sub_mul, ← mul_assoc, hP]

/-- The projection of the pants commutes with the boundary of the edges. -/
theorem wedgeNode_mul_edgeBoundary {P : Fin 3 → A} (hP : P 1 * P 0 * P 2 = 1)
    (mid : Fin (n + 1)) :
    wedgeNode * pantsEdgeBoundary P mid = wedgeBoundary P * wedgeEdge P := by
  ext u e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases e with ⟨i, k⟩ | i
  · by_cases hk : k = 0
    · subst hk
      simpa [wedgeNode, pantsEdgeBoundary, wedgeEdge, Finset.sum_sub_distrib] using
        (wedgeBoundary_mul_loopColumn hP i).symm
    · simp [wedgeNode, pantsEdgeBoundary, wedgeEdge, Finset.sum_sub_distrib, hk]
  · simp [wedgeNode, pantsEdgeBoundary, wedgeEdge, Finset.sum_sub_distrib]

/-- The lower face goes to zero: the product of the three loops is trivial. -/
theorem wedgeEdge_mul_faceBoundary {P : Fin 3 → A} (hP : P 2 * (P 1 * P 0) = 1)
    {mid : Fin (n + 1)} (hmid : mid ≠ 0) :
    wedgeEdge (n := n) P * pantsFaceBoundary P mid = 0 := by
  ext j f
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [wedgeEdge, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero, add_zero, zero_apply]
  cases f
  · simp only [pantsFaceBoundary, of_apply, Fin.le_zero_iff, hmid, if_false, if_true]
    fin_cases j
    · show 1 * 1 + 0 * P 0 + -P 2 * (P 1 * P 0) = 0
      simp [hP]
    · show 0 * 1 + 1 * P 0 + -(P 0 * P 2) * (P 1 * P 0) = 0
      have h : P 0 * P 2 * (P 1 * P 0) = P 0 := by rw [mul_assoc, hP, mul_one]
      simp [h]
  · simp [pantsFaceBoundary, hmid]

/-- The projection of the polygon commutes with the boundary, which is zero on the circle. -/
theorem polygonNode_mul_boundary (n : ℕ) : polygonNode n * polygonBoundary n = 0 := by
  ext u k
  simp [polygonNode, polygonBoundary, Matrix.mul_apply, Finset.sum_sub_distrib]

variable {a b c a' b' c' : Type*}

/-- The tensor product of a matrix over `A` and an integral one. -/
def tensorMatrix (F : Matrix a b A) (G : Matrix a' b' ℤ) : Matrix (a × a') (b × b') A :=
  of fun x y => G x.2 y.2 • F x.1 y.1

/-- Products of tensor products. -/
theorem tensorMatrix_mul [Fintype b] [Fintype b'] (F : Matrix a b A) (F' : Matrix b c A)
    (G : Matrix a' b' ℤ) (G' : Matrix b' c' ℤ) :
    tensorMatrix F G * tensorMatrix F' G' = tensorMatrix (F * F') (G * G') := by
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm]

/-- Tensor products with zero on the left. -/
@[simp] theorem tensorMatrix_zero_left (G : Matrix a' b' ℤ) :
    tensorMatrix (0 : Matrix a b A) G = 0 := by
  ext x y
  simp [tensorMatrix]

/-- Tensor products with zero on the right. -/
@[simp] theorem tensorMatrix_zero_right (F : Matrix a b A) :
    tensorMatrix F (0 : Matrix a' b' ℤ) = 0 := by
  ext x y
  simp [tensorMatrix]

end Gauge.SeifertTorsion

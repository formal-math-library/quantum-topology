/-
Homogeneous parts of a matrix between graded generators.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Homogeneous parts of matrices

Let the index type `G` of a square matrix carry a degree with values in a commutative group `Γ`,
and read the entry at `x`, `y` as the coefficient of `y` in the image of `x`.  The part of degree
`t` of a matrix keeps the entries with `deg y = deg x + t`.  This file shows that the product with
a homogeneous matrix commutes with taking parts, so that identities between matrices may be read
degree by degree.

## Main results

* `HomogeneousPart.part_mul_of_homogeneous`, `HomogeneousPart.mul_part_of_homogeneous`: taking
  parts commutes with multiplication by a homogeneous matrix.
* `HomogeneousPart.part_eq_zero_of_support`: a part vanishes outside the degrees of the entries.
* `HomogeneousPart.eq_sum_part`: a matrix is the sum of its parts in the degrees of its entries.
-/

namespace HomogeneousPart

variable {G Γ R : Type*} [AddCommGroup Γ] [DecidableEq Γ]

/-- The part of degree `t` of a matrix: the entries at `x`, `y` with `deg y = deg x + t`. -/
def part [Zero R] (deg : G → Γ) (t : Γ) (M : Matrix G G R) : Matrix G G R :=
  Matrix.of fun x y => if deg y = deg x + t then M x y else 0

/-- All nonzero entries of the matrix raise the degree by `a`. -/
def Homogeneous [Zero R] (deg : G → Γ) (a : Γ) (M : Matrix G G R) : Prop :=
  ∀ x y, M x y ≠ 0 → deg y = deg x + a

/-- The entries of a part of a matrix. -/
theorem part_apply [Zero R] (deg : G → Γ) (t : Γ) (M : Matrix G G R) (x y : G) :
    part deg t M x y = if deg y = deg x + t then M x y else 0 :=
  rfl

/-- A part is homogeneous of its degree. -/
theorem homogeneous_part [Zero R] (deg : G → Γ) (t : Γ) (M : Matrix G G R) :
    Homogeneous deg t (part deg t M) := by
  intro x y h
  by_contra h'
  exact h (if_neg h')

/-- A part vanishes if no entry of the matrix has its degree. -/
theorem part_eq_zero_of_support [Zero R] {deg : G → Γ} {t : Γ} {M : Matrix G G R}
    (h : ∀ x y, M x y ≠ 0 → deg y ≠ deg x + t) : part deg t M = 0 := by
  ext x y
  rw [part_apply]
  split_ifs with h'
  · by_contra h0
    exact h x y h0 h'
  · rfl

/-- Taking a part is additive. -/
theorem part_add [AddMonoid R] (deg : G → Γ) (t : Γ) (M N : Matrix G G R) :
    part deg t (M + N) = part deg t M + part deg t N := by
  ext x y
  simp only [part_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- The part of the zero matrix is zero. -/
theorem part_zero [Zero R] (deg : G → Γ) (t : Γ) : part deg t (0 : Matrix G G R) = 0 :=
  part_eq_zero_of_support fun _ _ h => absurd rfl h

/-- A matrix is the sum of its parts in a finite set of degrees that contains the degrees of all
its entries. -/
theorem eq_sum_part [AddCommMonoid R] {deg : G → Γ} (T : Finset Γ) {M : Matrix G G R}
    (h : ∀ x y, M x y ≠ 0 → deg y - deg x ∈ T) : M = ∑ t ∈ T, part deg t M := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  have e : ∀ t, deg y = deg x + t ↔ t = deg y - deg x := fun t => by
    constructor
    · intro ht
      rw [ht]
      abel
    · intro ht
      rw [ht]
      abel
  simp only [part_apply, e, Finset.sum_ite_eq']
  split_ifs with h'
  · rfl
  · by_contra h0
    exact h' (h x y h0)

variable [NonUnitalNonAssocSemiring R] [Fintype G]

/-- Taking parts commutes with multiplication by a homogeneous matrix on the right. -/
theorem part_mul_of_homogeneous {deg : G → Γ} {a : Γ} {N : Matrix G G R}
    (hN : Homogeneous deg a N) (t : Γ) (M : Matrix G G R) :
    part deg (t + a) (M * N) = part deg t M * N := by
  ext x z
  rw [part_apply, Matrix.mul_apply, Matrix.mul_apply]
  have e : ∀ y, N y z ≠ 0 → (deg z = deg x + (t + a) ↔ deg y = deg x + t) := fun y hy => by
    rw [hN y z hy, ← add_assoc]
    exact add_left_inj a
  split_ifs with h
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : N y z = 0
    · rw [hy, mul_zero, mul_zero]
    · rw [part_apply, if_pos ((e y hy).1 h)]
  · refine (Finset.sum_eq_zero fun y _ => ?_).symm
    by_cases hy : N y z = 0
    · rw [hy, mul_zero]
    · rw [part_apply, if_neg fun h' => h ((e y hy).2 h'), zero_mul]

/-- Taking parts commutes with multiplication by a homogeneous matrix on the left. -/
theorem mul_part_of_homogeneous {deg : G → Γ} {a : Γ} {N : Matrix G G R}
    (hN : Homogeneous deg a N) (t : Γ) (M : Matrix G G R) :
    part deg (a + t) (N * M) = N * part deg t M := by
  ext x z
  rw [part_apply, Matrix.mul_apply, Matrix.mul_apply]
  have e : ∀ y, N x y ≠ 0 → (deg z = deg x + (a + t) ↔ deg z = deg y + t) := fun y hy => by
    rw [hN x y hy, add_assoc]
  split_ifs with h
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : N x y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [part_apply, if_pos ((e y hy).1 h)]
  · refine (Finset.sum_eq_zero fun y _ => ?_).symm
    by_cases hy : N x y = 0
    · rw [hy, zero_mul]
    · rw [part_apply, if_neg fun h' => h ((e y hy).2 h'), mul_zero]

end HomogeneousPart

import Canon.Lemmas.LieSuper.SuperMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The bracket of `gl(1|1)` in coordinates

The super vector space of dimension `1 + 1` has one even and one odd basis vector.  Its `2 × 2`
matrices are graded by `Matrix.parityPart`: diagonal matrices are even and antidiagonal matrices
are odd.  This file writes the supercommutator of two such matrices entry by entry and checks
that on homogeneous matrices it is `x * y - (-1)^(i j) y * x`.
-/

namespace LieSuperalgebraB.Witness

open Matrix

/-- The degrees of the two basis vectors of the super vector space of dimension `1 + 1`. -/
def deg11 : Fin 2 → ZMod 2 := ![0, 1]

/-- The supercommutator of two `2 × 2` matrices over the super vector space of dimension `1 + 1`,
entry by entry. -/
def gl11Br (x y : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![x 0 1 * y 1 0 + y 0 1 * x 1 0,
      x 0 0 * y 0 1 - y 0 0 * x 0 1 + x 0 1 * y 1 1 - y 0 1 * x 1 1;
    x 1 0 * y 0 0 - y 1 0 * x 0 0 + x 1 1 * y 1 0 - y 1 1 * x 1 0,
      x 1 0 * y 0 1 + y 1 0 * x 0 1]

/-- The supercommutator of `gl(1|1)` as a bilinear map. -/
def gl11Bracket :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  LinearMap.mk₂ ℚ gl11Br
    (fun x x' y => by
      ext a b; fin_cases a <;> fin_cases b <;> simp [gl11Br] <;> ring)
    (fun c x y => by
      ext a b; fin_cases a <;> fin_cases b <;> simp [gl11Br] <;> ring)
    (fun x y y' => by
      ext a b; fin_cases a <;> fin_cases b <;> simp [gl11Br] <;> ring)
    (fun c x y => by
      ext a b; fin_cases a <;> fin_cases b <;> simp [gl11Br] <;> ring)

/-- The entries of the bracket of `gl(1|1)`. -/
theorem gl11Bracket_apply (x y : Matrix (Fin 2) (Fin 2) ℚ) : gl11Bracket x y = gl11Br x y :=
  rfl

/-- An even `2 × 2` matrix is diagonal. -/
theorem apply_eq_zero_of_mem_even {x : Matrix (Fin 2) (Fin 2) ℚ} (hx : x ∈ parityPart deg11 0) :
    x 0 1 = 0 ∧ x 1 0 = 0 :=
  ⟨hx 0 1 (by simp [deg11]), hx 1 0 (by simp [deg11])⟩

/-- An odd `2 × 2` matrix is antidiagonal. -/
theorem apply_eq_zero_of_mem_odd {x : Matrix (Fin 2) (Fin 2) ℚ} (hx : x ∈ parityPart deg11 1) :
    x 0 0 = 0 ∧ x 1 1 = 0 :=
  ⟨hx 0 0 (by simp [deg11]), hx 1 1 (by simp [deg11])⟩

/-- On homogeneous matrices of degrees `i` and `j` the bracket of `gl(1|1)` is
`x * y - (-1)^(i j) y * x`. -/
theorem gl11Bracket_of_mem (i j : ZMod 2) (x y : Matrix (Fin 2) (Fin 2) ℚ)
    (hx : x ∈ parityPart deg11 i) (hy : y ∈ parityPart deg11 j) :
    gl11Bracket x y = x * y - (-1 : ℚ) ^ (i.val * j.val) • (y * x) := by
  rw [gl11Bracket_apply]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · obtain ⟨hx1, hx2⟩ := apply_eq_zero_of_mem_even hx
    obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_even hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11Br, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2] <;> ring
  · obtain ⟨hx1, hx2⟩ := apply_eq_zero_of_mem_even hx
    obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_odd hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11Br, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2]
    all_goals ring
  · obtain ⟨hx1, hx2⟩ := apply_eq_zero_of_mem_odd hx
    obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_even hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11Br, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2]
    all_goals ring
  · obtain ⟨hx1, hx2⟩ := apply_eq_zero_of_mem_odd hx
    obtain ⟨hy1, hy2⟩ := apply_eq_zero_of_mem_odd hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11Br, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2, ZMod.val_one]

end LieSuperalgebraB.Witness

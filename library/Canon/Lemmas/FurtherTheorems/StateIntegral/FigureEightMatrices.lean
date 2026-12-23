/-
The Neumann–Zagier matrices of the figure-eight knot.
-/
import Canon.KnotResurgence.NeumannZagier

/-!
# The Neumann–Zagier matrices of the figure-eight knot

Dimofte and Garoufalidis give for the figure-eight knot the matrices `A = (2 2; 1 1)`,
`B = (1 1; 1 0)` and `ν = (2, 1)`.

* `FurtherTheorems.StateIntegral.FigureEight.pair`: the points of the lattice of integer parameters.
* `FurtherTheorems.StateIntegral.FigureEight.HasMatrices`: the data with these matrices.
-/

open scoped Matrix

namespace FurtherTheorems.StateIntegral.FigureEight

/-- The point `(a, b)` of the lattice. -/
def pair (a b : ℤ) : Bool → ℤ := fun j => if j then b else a

@[simp] theorem pair_false (a b : ℤ) : pair a b false = a := rfl

@[simp] theorem pair_true (a b : ℤ) : pair a b true = b := rfl

/-- Every point of the lattice is a pair. -/
theorem pair_eta (l : Bool → ℤ) : pair (l false) (l true) = l := by
  funext j
  cases j <;> rfl

theorem pair_dot (a b c d : ℤ) : pair a b ⬝ᵥ pair c d = a * c + b * d := by
  simp [dotProduct, add_comm]

theorem pair_add (a b c d : ℤ) : pair a b + pair c d = pair (a + c) (b + d) := by
  funext j
  cases j <;> rfl

theorem single_false : (Pi.single false 1 : Bool → ℤ) = pair 1 0 := by
  funext j
  cases j <;> rfl

theorem single_true : (Pi.single true 1 : Bool → ℤ) = pair 0 1 := by
  funext j
  cases j <;> rfl

/-- The datum has the matrices of the figure-eight knot. -/
structure HasMatrices (D : NeumannZagierDatum Bool) : Prop where
  /-- The exponents of the shapes. -/
  A : D.A = Matrix.of fun i _ => if i then 1 else 2
  /-- The exponents of `1 - 1/z`. -/
  B : D.B = Matrix.of fun i j => if i then (if j then 0 else 1) else 1
  /-- The right-hand sides. -/
  ν : D.ν = fun i => if i then 1 else 2

variable {D : NeumannZagierDatum Bool}

/-- The inverse of `B`. -/
theorem inv_B (hD : HasMatrices D) : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ =
    Matrix.of fun i j => if i then (if j then -1 else 1) else if j then 1 else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hD.B]
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply]

theorem quadraticMatrix_eq (hD : HasMatrices D) : D.quadraticMatrix = Matrix.of fun _ _ => 1 := by
  rw [NeumannZagierDatum.quadraticMatrix, inv_B hD, hD.A]
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply] <;> norm_num

/-- The shift of the parameters of the state integral. -/
theorem inv_B_mulVec_sub (hD : HasMatrices D) : ((D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i =>
    D.ν i - ∑ j, D.A i j) = fun _ => -1 := by
  rw [inv_B hD, hD.A, hD.ν]
  funext i
  cases i <;> norm_num [Matrix.mulVec, dotProduct]

end FurtherTheorems.StateIntegral.FigureEight

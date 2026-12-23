import Canon.Lemmas.Grid.AlexanderCount
import Canon.Published.Grid.MinesweeperMatrix
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The minesweeper matrix of a grid diagram

The minesweeper matrix of a grid diagram has the entries `∏ c, t_c ^ (-w_c)`, where `w_c` is the
winding number of the component `c` about a lattice point.  `Grid.Diagram.weightMatrix` is a matrix
over the field with two elements with entries that are powers of one variable `t`.  The exponent at
`(i, j)` is `i` plus the winding number of the whole link, so the second matrix arises from the
first: put `t⁻¹` for every variable and multiply the row `i` by `t ^ i`.

## Main results

* `weight_eq`: the exponents of the matrix `Grid.Diagram.weightMatrix` as winding numbers.
* `map_toLaurent_weightMatrix`: the relation between the two matrices.
-/

open Finset LaurentPolynomial

namespace Published.Links.MinesweeperMatrix

open Published.Grid (minesweeperMatrix)
open Published3.Grid (windingNumber)

variable {n : ℕ} (G : _root_.Grid.Diagram n)

/-- The weight of a lattice point is the number of its vertical circle plus the winding number of
the link about the point. -/
theorem weight_eq (i j : Fin n) : (G.weight i j : ℤ) = i + ∑ c, windingNumber G c i j := by
  have h1 : ∑ c, windingNumber G c i j =
      ∑ k, if k < i then ((if j ≤ G.X k then 1 else 0) - (if j ≤ G.O k then 1 else 0) : ℤ)
        else 0 := by
    refine Eq.trans (sum_congr rfl fun c _ => ?_) (sum_fiberwise univ G.comp _)
    change _ = ∑ k ∈ G.columns c, _
    rw [windingNumber, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fin.lt_def, Fin.le_def]
    split_ifs <;> omega
  have h2 : ((i : ℕ) : ℤ) = ∑ k : Fin n, if k < i then 1 else 0 := by
    rw [sum_boole, ← Fin.card_Iio]
    congr 2
    ext k
    simp
  rw [h1, h2, _root_.Grid.Diagram.weight, ← sum_add_distrib]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> omega

/-- The homomorphism that puts `t⁻¹` for every variable of the minesweeper matrix. -/
noncomputable def oneVariable (R : Type*) [CommSemiring R] :
    AddMonoidAlgebra R (G.Component → ℤ) →+* R[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom R (-∑ c, Pi.evalAddMonoidHom (fun _ : G.Component => ℤ) c)

/-- **Minesweeper matrices.**  The matrix `Grid.Diagram.weightMatrix` of a grid diagram arises from
its minesweeper matrix `Published.Grid.minesweeperMatrix` over the field with two elements: every
variable is replaced by `t⁻¹` and the row `i` is multiplied by `t ^ i`. -/
theorem map_toLaurent_weightMatrix :
    G.weightMatrix.map Polynomial.toLaurent =
      Matrix.diagonal (fun i : Fin n => T (i : ℕ)) *
        (minesweeperMatrix (ZMod 2) G).map (oneVariable G (ZMod 2)) := by
  ext1 i j
  rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.map_apply, minesweeperMatrix, Matrix.of_apply,
    oneVariable, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    _root_.Grid.Diagram.weightMatrix, Matrix.of_apply, Polynomial.toLaurent_X_pow, weight_eq, T_add]
  refine congrArg (_ * T ·) ?_
  simp

end Published.Links.MinesweeperMatrix

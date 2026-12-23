/-
The grid circles in the three-sphere: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.FloerAnalysis.Grid.CliffordDiagram
import Canon.Published2.Grid.ThreeSphere

/-!
# The grid circles on the Clifford torus

The proofs include the torus of two angles in the three-sphere as the Clifford torus and carry the
circles of a grid diagram along.  The inclusion is the official parametrisation of the Clifford
torus, and both families of circles are the official ones, for every grid number.
-/

namespace Published2.Links.Grid

/-- The inclusion of the torus of two angles in the three-sphere is the official parametrisation of
the Clifford torus. -/
theorem cliffordInclusion_eq (p : HeegaardFloer.AngleTorus) :
    FloerAnalysis.Grid.cliffordInclusion p = Published3.cliffordTorusMap p := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> exact div_eq_inv_mul _ _

/-- The `k`-th lower circle is the official circle `α` with the same number, for every grid number.
The proofs number these circles by `1 + n - 1` in place of `n`. -/
theorem lowerGridCircle_eq (n : ℕ) (k : Fin (1 + n - 1)) :
    FloerAnalysis.Grid.lowerGridCircle n k =
      ToroidalGrid.alphaCircle n (k.cast (Nat.add_sub_cancel_left 1 n)) :=
  funext fun _ => cliffordInclusion_eq _

/-- The `k`-th upper circle is the official circle `β` with the same number, for every grid number.
The proofs number these circles by `1 + n - 1` in place of `n`. -/
theorem upperGridCircle_eq (n : ℕ) (k : Fin (1 + n - 1)) :
    FloerAnalysis.Grid.upperGridCircle n k =
      ToroidalGrid.betaCircle n (k.cast (Nat.add_sub_cancel_left 1 n)) :=
  funext fun _ => cliffordInclusion_eq _

end Published2.Links.Grid

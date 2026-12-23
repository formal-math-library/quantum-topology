/-
The Hopf algebra maps of a Frobenius kernel of the general linear group on the generic matrix.
-/
import Canon.Published3.AlgebraicGroup.GLFrobeniusKernel

/-!
# The entries of the generic matrix

The values of the comultiplication, the counit and the antipode of the coordinate algebra
`Published3.GLFrobeniusKernel k n p r` on the entries of the generic matrix.
-/

open TensorProduct

namespace Published3.GLFrobeniusKernel

variable {k : Type*} [CommRing k] {n : Type*} [DecidableEq n] [Fintype n] {p r : ℕ} [CharP k p]
  [Fact p.Prime]

theorem comul_entry (i j : n) :
    Coalgebra.comul (R := k) (entry k n p r i j) =
      ∑ l, entry k n p r i l ⊗ₜ[k] entry k n p r l j :=
  (lift_entry _ (map_mul_map _ _) i j).trans <| by simp [Matrix.mul_apply]

theorem counit_entry (i j : n) :
    Coalgebra.counit (R := k) (entry k n p r i j) = (1 : Matrix n n k) i j :=
  lift_entry 1 (Matrix.map_one _ (map_zero (frobeniusPow k p r k)) (map_one _)) i j

theorem antipode_entry (i j : n) :
    HopfAlgebra.antipode k (entry k n p r i j) = (entry k n p r)⁻¹ i j :=
  lift_entry _ inv_map i j

end Published3.GLFrobeniusKernel

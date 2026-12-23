/-
The Cauchy-Binet formula for the minors of a product of matrices.
-/
import Canon.Lemmas.SUnitEquation.CompoundAlgebra
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.Basic

/-!
# The Cauchy-Binet formula

A minor of a product of two matrices is the sum, over the increasing choices of as many inner
indices as the minor has rows, of the product of the two minors that they cut out: the product
rule `SUnitEquation.minors_mul`, with the sets of indices read as increasing tuples and the rows
and columns of the minor arbitrary.

## Main results

* `GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding`: the formula.
-/

namespace GarsideBaxter

open Matrix

variable {R : Type*} [CommRing R] {n p q : Type*} [Fintype n] [LinearOrder n] {k : ℕ}

/-- **The Cauchy-Binet formula.** -/
theorem det_submatrix_mul_eq_sum_orderEmbedding (A : Matrix p n R)
    (B : Matrix n q R) (r : Fin k → p) (c : Fin k → q) :
    ((A * B).submatrix r c).det =
      ∑ s : Fin k ↪o n, (A.submatrix r s).det * (B.submatrix s c).det := by
  let e : (Fin k ↪o n) ≃ SUnitEquation.Sub n k :=
    { toFun := fun s => ⟨Finset.univ.map s.toEmbedding, by simp⟩
      invFun := fun t => t.1.orderEmbOfFin t.2
      left_inv := fun s => (Finset.orderEmbOfFin_unique' _ fun i => by simp).symm
      right_inv := fun t => Subtype.ext (Finset.map_orderEmbOfFin_univ t.1 t.2) }
  let u : SUnitEquation.Sub (Fin k) k := ⟨Finset.univ, Finset.card_fin k⟩
  have hu : (u.1.orderEmbOfFin u.2 : Fin k → Fin k) = id :=
    (Finset.orderEmbOfFin_unique u.2 (fun i => Finset.mem_univ i) strictMono_id).symm
  have h := congrFun (congrFun
    (SUnitEquation.minors_mul (q := k) (A.submatrix r id) (B.submatrix id c)) u) u
  simp only [SUnitEquation.minors, Matrix.mul_apply, hu, submatrix_submatrix, Function.comp_id,
    Function.id_comp, submatrix_id_id] at h
  rw [Matrix.submatrix_mul A B r id c Function.bijective_id, h, ← e.symm.sum_comp]
  rfl

end GarsideBaxter

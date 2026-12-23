import Canon.Lemmas.Cluster.Farey.TaggedCoefficient
import Canon.Published.Cluster.YSeed

/-!
# The coefficients at the sides of a square

When the diagonal of a square in a triangulated surface is exchanged, the coefficients at the sides
of the square change by the factors `Cluster.Farey.CuspModel.sideFactor`. These are the factors of
the mutation `Published.Cluster.YSeed.mutate` of a Y-seed at the diagonal.

## Main definitions

* `Published.Links.Cluster.squareSeed`: the Y-seed of a square that is cut into two triangles.

## Main results

* `Published.Links.Cluster.sideFactor_eq`: the factors are the coefficients of the mutated square.
* `Published.Links.Cluster.mutate_y_eq_mul_sideFactor`: the factors in any Y-seed.
-/

namespace Published.Links.Cluster

open ClusterAlgebra Published.Cluster
open _root_.Cluster.Farey.CuspModel (sideFactor)

variable {P : Type*} [CoefficientSemifield P]

/-- The Y-seed of a square that is cut into two triangles. The labels `0`, `1`, `2` and `3` are the
sides in counterclockwise order and have the coefficient `1`; the label `4` is the diagonal, which
cuts off the sides `0` and `1` from the other two and has the coefficient `K`. The entry of the
exchange matrix at two edges of one triangle is `1` if the second edge is the next one clockwise,
and `-1` otherwise. -/
def squareSeed (K : P) : YSeed P (Fin 5) where
  y := ![1, 1, 1, 1, K]
  B := !![0, -1, 0, 0, 1; 1, 0, 0, 0, -1; 0, 0, 0, -1, 1; 0, 0, 1, 0, -1; -1, 1, -1, 1, 0]
  skewSymmetrizable := ⟨1, fun _ => one_pos, by decide⟩

/-- Let `k` and `j` be labels of a Y-seed whose entry `b_kj` is that of the diagonal and the side
`i` of a square. The mutation at `k` multiplies the coefficient at `j` by the factor
`Cluster.Farey.CuspModel.sideFactor` of this side. -/
theorem mutate_y_eq_mul_sideFactor {ι : Type*} [DecidableEq ι] (Y : YSeed P ι) {j k : ι}
    (hjk : j ≠ k) {i : Fin 4} (h : Y.B k j = ![-1, 1, -1, 1] i) :
    (Y.mutate k).y j = Y.y j * sideFactor (Y.y k) i := by
  fin_cases i <;> simp_all [YSeed.mutate, sideFactor, div_eq_mul_inv, mul_assoc]

/-- **`Cluster.Farey.CuspModel.sideFactor` agrees with `Published.Cluster.YSeed.mutate`.** The
factor of the side `i` of a square is the coefficient that this side has after the mutation at the
diagonal, if it had the coefficient `1` before. -/
theorem sideFactor_eq (K : P) (i : Fin 4) :
    sideFactor K i = ((squareSeed K).mutate 4).y i.castSucc := by
  refine Eq.trans ?_ (mutate_y_eq_mul_sideFactor (i := i) _ (Fin.castSucc_lt_last i).ne
    (by fin_cases i <;> rfl)).symm
  fin_cases i <;> exact (one_mul _).symm

end Published.Links.Cluster

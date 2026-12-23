/-
Weights on the cells of the grid diagram of a link, balanced at the corner of a tile.
-/
import Canon.Lemmas.FloerLinks.Detection.Twist.Gauge

/-!
# Weights balanced at a corner of a tile

A weight on the cells of a link diagram has a potential on the states when, on every component,
the columns and the rows carry the same total
(`FloerLinks.Detection.exists_weightPotential`).  Any weight gets this property by adding, for
every cell, two cells and the negative of the lower left corner of a given tile
(`FloerLinks.Detection.loopSum`); this keeps the cells inside the tile and, when the weight is
not negative, does not lower the others except that corner.
-/

open Finset Grid

namespace FloerLinks.Detection

variable {n : ℕ} (G : Grid.Diagram n)

variable (T : RectB n)

/-- The cell `q`, the two cells that lead its row and its column to the lower left corner of the
tile `T`, and minus that corner, as a weight. -/
def loopWeight (q p : Fin n × Fin n) : ℤ :=
  (if p = q then 1 else 0) + (if p = (G.O.symm q.2, T.bottom) then 1 else 0) +
    (if p = (T.left, G.O q.1) then 1 else 0) - (if p = (T.left, T.bottom) then 1 else 0)

/-- A weight made balanced at the lower left corner of the tile `T`. -/
def loopSum (w : Fin n × Fin n → ℤ) (p : Fin n × Fin n) : ℤ :=
  ∑ q, w q * loopWeight G T q p

/-- On every component the balanced weight has the same total on the columns as on the rows. -/
theorem sum_component_loopSum (w : Fin n × Fin n → ℤ) (i₀ : Fin n) :
    ∑ i ∈ univ.filter (fun i => G.comp i = G.comp i₀),
      ((∑ j, loopSum G T w (i, j)) - ∑ l, loopSum G T w (l, G.O i)) = 0 := by
  set c := G.comp i₀
  refine Eq.trans ?_ (show ∑ p, loopSum G T w p * ((if G.comp p.1 = c then 1 else 0) -
    (if G.comp (G.O.symm p.2) = c then 1 else 0)) = 0 from ?_)
  · simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_filter]
    congr 1
    · rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    · rw [Fintype.sum_prod_type_right, ← Equiv.sum_comp G.O
        (fun j => ∑ i, if G.comp (G.O.symm j) = c then loopSum G T w (i, j) else 0)]
      exact sum_congr rfl fun i _ => by
        rw [Equiv.symm_apply_apply]
        split_ifs <;> simp
  simp only [loopSum, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun q _ => ?_
  simp only [mul_assoc, ← mul_sum]
  refine mul_eq_zero_of_right _ ?_
  simp only [loopWeight, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true, Equiv.symm_apply_apply]
  abel

/-- Inside the tile the balanced weight is the weight. -/
theorem loopSum_of_inTileBlock (w : Fin n × Fin n → ℤ) {p : Fin n × Fin n}
    (hp : InOpenArc T.left T.right p.1 ∧ InOpenArc T.bottom T.top p.2) :
    loopSum G T w p = w p := by
  have hl : p.1 ≠ T.left := fun e => by
    have := hp.1
    rw [e] at this
    unfold InOpenArc at this
    omega
  have hb : p.2 ≠ T.bottom := fun e => by
    have := hp.2
    rw [e] at this
    unfold InOpenArc at this
    omega
  simp [loopSum, loopWeight, Prod.ext_iff, hl, hb]
  rw [Fintype.sum_eq_single p fun q hq => if_neg fun h => hq (Prod.ext h.1.symm h.2.symm)]
  simp

/-- Off the lower left corner the balanced weight of a weight that is not negative is at least
the weight. -/
theorem le_loopSum {w : Fin n × Fin n → ℤ} (hw : ∀ q, 0 ≤ w q) {p : Fin n × Fin n}
    (hp : p ≠ (T.left, T.bottom)) : w p ≤ loopSum G T w p := by
  have h0 : ∀ q, 0 ≤ loopWeight G T q p := fun q => by
    unfold loopWeight
    rw [if_neg hp]
    split_ifs <;> norm_num
  have h1 : 1 ≤ loopWeight G T p p := by
    unfold loopWeight
    rw [if_neg hp, if_pos rfl]
    split_ifs <;> norm_num
  calc w p ≤ w p * loopWeight G T p p := le_mul_of_one_le_right (hw p) h1
    _ ≤ loopSum G T w p := single_le_sum (f := fun q => w q * loopWeight G T q p)
      (fun q _ => mul_nonneg (hw q) (h0 q)) (mem_univ p)

end FloerLinks.Detection

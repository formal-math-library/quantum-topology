/-
The Hennings sum of a sliced link diagram depends on the legs of the R-matrix only through the
two-tensor that they present.
-/
import Canon.Lemmas.Hennings.PassageCount
import Canon.Lemmas.Hennings.TensorSum

/-!
# The presentation of the R-matrix is a harmless choice

The Hennings algorithm on a sliced link diagram (`Hennings.closureBracket.sum`) is written with
a presentation `R = ∑ j, s j ⊗ t j` of the universal R-matrix.  When the walks start from one
base point on each component, they pass every crossing exactly once over and exactly once under
(`Hennings.closureBracket.IsBasePoints.countP_passages`), so the product of the values of the
linear form is linear in each leg of each crossing, and the sum over the terms of the
presentation depends on the tensor `R` only (`Hennings.sum_wordsValue_eq_of_sum_tmul_eq`).
Nothing is asked of the linear form, of the unit `G` or of the tensor.

## Main results

* `Hennings.closureBracket.sum_eq_of_sum_tmul_eq`: two presentations of one two-tensor, over any
  two index types, give the same sum of the products of the beads.
-/

namespace Hennings

open Diagram HopfAlgebra TensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The power `S ^ h` of the antipode, computed with the unit `G`, as a linear map. -/
def antipodePowLin (G : Hˣ) (h : ℤ) : H →ₗ[k] H where
  toFun := antipodePow k G h
  map_add' x y := by
    unfold antipodePow
    split_ifs <;> simp [mul_add, add_mul]
  map_smul' c x := by
    unfold antipodePow
    split_ifs <;> simp

/-- The linear map that the passage `p = (c, o, h)` of a walk on the sliced word `w` applies to
the leg that it meets: `S ^ (h + 1)`, after the antipode on the overpassing strand of a
`crossNeg`. -/
def closureBracket.legMap (G : Hˣ) (w : List (List Elementary)) (p : ℕ × Bool × ℤ) :
    H →ₗ[k] H :=
  antipodePowLin G (p.2.2 + 1) ∘ₗ
    (if p.2.1 = true ∧
        Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * p.1) (0, false, 0)) = true then
      antipode k
    else LinearMap.id)

/-- The bead of a passage is the image, under the linear map of the passage, of the leg that
the index of the crossing selects. -/
theorem closureBracket.bead_eq_legBead {ι : Type*} (G : Hˣ) (s t : ι → H)
    (w : List (List Elementary)) (f : Fin ((Sliced.dartEnds w).length / 4) → ι) :
    closureBracket.bead k G s t w f =
      legBead (closureBracket.legMap (k := k) G w) (fun c => s (f c)) (fun c => t (f c)) := by
  funext p
  unfold closureBracket.bead legBead closureBracket.legMap antipodePowLin
  by_cases h : p.1 < (Sliced.dartEnds w).length / 4
  · rw [dif_pos h, dif_pos h]
    cases p.2.1 <;>
      cases Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * p.1) (0, false, 0)) <;> simp
  · rw [dif_neg h, dif_neg h]

/-- **The presentation of the R-matrix is a harmless choice.**  If `gs` are base points of the
sliced link diagram `w`, one on each component, two presentations
`∑ j, s j ⊗ t j = ∑ j, s' j ⊗ t' j` of one two-tensor, over any two index types, give the same
sum of the products of the beads, for every linear form `lam` and every unit `G`. -/
theorem closureBracket.sum_eq_of_sum_tmul_eq {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (lam : H →ₗ[k] k) (G : Hˣ) {s t : ι → H} {s' t' : ι' → H}
    (h : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)} (hgs : closureBracket.IsBasePoints w gs) :
    closureBracket.sum lam G s t w gs = closureBracket.sum lam G s' t' w gs := by
  unfold closureBracket.sum
  simp only [closureBracket.bead_eq_legBead]
  exact sum_wordsValue_eq_of_sum_tmul_eq lam (Sliced.passages w)
    (fun g => ((G ^ (Sliced.whitneyDegree w g - 1) : Hˣ) : H)) (closureBracket.legMap G w) gs
    (fun c o => hgs.countP_passages c.isLt o) s t s' t' h

end Hennings

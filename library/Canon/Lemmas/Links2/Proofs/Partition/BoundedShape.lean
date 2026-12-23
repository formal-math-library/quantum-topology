import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.Young.Covers
import Canon.Other.Proofs.Lemmas.Combinatorics.BoundedShape
import Canon.RootSystem.SlPartition

/-!
# Shapes with a bounded number of rows

The proofs write a partition with at most `n` rows and `k` boxes as the family of its `n` row
lengths, `Canon.BoundedShape n k`. Such families are the Young diagrams with at most `n` rows and
`k` boxes; adding a box is the covering relation of Young's lattice, and the weight of `SL(n)` is
the official one.

## Main definitions and results

* `Published2.Links.Partition.shapeEquiv`: the bijection with Young diagrams.
* `Published2.Links.Partition.covers_iff`: one shape arises from another one by adding a box exactly
  when its Young diagram covers the other.
* `Published2.Links.Partition.weight_eq_slWeight`: the weights agree.
-/

namespace Published2.Links.Partition

open Canon YoungDiagram

variable {n k : ℕ}

/-- The length of row `i` of a shape, which is `0` from row `n` on. -/
def shapeRow (μ : BoundedShape n k) (i : ℕ) : ℕ := if h : i < n then μ.1 ⟨i, h⟩ else 0

/-- The row lengths decrease. -/
theorem antitone_shapeRow (μ : BoundedShape n k) : Antitone (shapeRow μ) := fun i j hij => by
  simp only [shapeRow]
  split_ifs with h h'
  · exact μ.antitone (Fin.mk_le_mk.2 hij)
  · exact absurd (hij.trans_lt h) h'
  · exact Nat.zero_le _
  · exact le_rfl

/-- The Young diagram of a shape with at most `n` rows. -/
def toYoung (μ : BoundedShape n k) : YoungDiagram := ofRows n (shapeRow μ) (antitone_shapeRow μ)

/-- The row lengths of the Young diagram of a shape. -/
theorem rowLen_toYoung (μ : BoundedShape n k) (i : ℕ) : (toYoung μ).rowLen i = shapeRow μ i := by
  rw [toYoung, rowLen_ofRows, ite_eq_left_iff]
  exact fun h => (dif_neg h : shapeRow μ i = 0).symm

/-- The first `n` row lengths of the Young diagram of a shape. -/
theorem rowLen_toYoung_fin (μ : BoundedShape n k) (i : Fin n) : (toYoung μ).rowLen i = μ.1 i :=
  (rowLen_toYoung μ i).trans (dif_pos i.2)

/-- The Young diagram of a shape has at most `n` rows. -/
theorem colLen_toYoung_le (μ : BoundedShape n k) : (toYoung μ).colLen 0 ≤ n := by
  rw [colLen_le_iff, mem_iff_lt_rowLen, rowLen_toYoung, shapeRow, dif_neg (lt_irrefl n)]
  exact lt_irrefl 0

/-- The Young diagram of a shape with `k` boxes has `k` boxes. -/
theorem card_toYoung (μ : BoundedShape n k) : (toYoung μ).card = k := by
  rw [card_eq_sum (colLen_toYoung_le μ), Finset.sum_range]
  exact (Finset.sum_congr rfl fun i _ => rowLen_toYoung_fin μ i).trans μ.sum_eq

/-- **Shapes are Young diagrams.** The families of `n` decreasing row lengths with sum `k` are the
row lengths of the Young diagrams with at most `n` rows and `k` boxes. -/
def shapeEquiv (n k : ℕ) : BoundedShape n k ≃ {ν : YoungDiagram // ν.colLen 0 ≤ n ∧ ν.card = k} where
  toFun μ := ⟨toYoung μ, colLen_toYoung_le μ, card_toYoung μ⟩
  invFun ν := ⟨fun i => ν.1.rowLen i, fun _ _ h => ν.1.rowLen_anti _ _ h,
    (Finset.sum_range _).symm.trans ((card_eq_sum ν.2.1).symm.trans ν.2.2)⟩
  left_inv μ := Subtype.ext (funext (rowLen_toYoung_fin μ))
  right_inv ν := Subtype.ext (YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => by
    rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_toYoung, shapeRow]
    split_ifs with h
    · rfl
    · rw [rowLen_eq_zero_of_colLen_zero_le (ν.2.1.trans (not_lt.1 h))]))

/-- The Young diagram of a shape lies in that of another shape exactly when no row is longer. -/
theorem toYoung_le_iff {m : ℕ} {μ : BoundedShape n k} {lam : BoundedShape n m} :
    toYoung μ ≤ toYoung lam ↔ μ.1 ≤ lam.1 := by
  constructor
  · intro h i
    rw [← rowLen_toYoung_fin μ, ← rowLen_toYoung_fin lam]
    exact le_of_forall_lt fun j hj => mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 hj))
  · rintro h ⟨i, j⟩ hc
    rw [mem_iff_lt_rowLen, rowLen_toYoung, shapeRow] at hc ⊢
    split_ifs at hc ⊢ with hi
    · exact hc.trans_le (h _)
    · exact hc

/-- **Adding a box.** A shape arises from another one by adding a box exactly when its Young diagram
covers that of the other in Young's lattice. -/
theorem covers_iff (μ : BoundedShape n k) (lam : BoundedShape n (k + 1)) :
    μ.Covers lam ↔ toYoung μ ⋖ toYoung lam := by
  rw [covBy_iff, card_toYoung, card_toYoung, and_iff_left rfl, toYoung_le_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [hi]
    exact le_update_self_iff.2 (Nat.le_succ _)
  · intro h
    have hlt : ∑ i, μ.1 i < ∑ i, lam.1 i := by rw [μ.sum_eq, lam.sum_eq]; exact k.lt_succ_self
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hle : Function.update μ.1 i (μ.1 i + 1) ≤ lam.1 := update_le_iff.2 ⟨hi, fun j _ => h j⟩
    have hsum : ∑ j, Function.update μ.1 i (μ.1 i + 1) j = ∑ j, lam.1 j := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), add_right_comm, ← Finset.erase_eq,
        Finset.add_sum_erase _ _ (Finset.mem_univ i), μ.sum_eq, lam.sum_eq]
    exact ⟨i, funext fun j => ((Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 hsum j
      (Finset.mem_univ j)).symm⟩

/-- **Weights agree.** The weight of `SL(n)` of a shape is the official weight of its Young diagram,
in the coordinates of the fundamental weights. -/
theorem weight_eq_slWeight (μ : BoundedShape n k) : μ.weight = (toYoung μ).slWeight n :=
  funext fun j => (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (rowLen_toYoung_fin μ ⟨j, by omega⟩)
    (rowLen_toYoung_fin μ ⟨j + 1, by omega⟩)).symm

end Published2.Links.Partition

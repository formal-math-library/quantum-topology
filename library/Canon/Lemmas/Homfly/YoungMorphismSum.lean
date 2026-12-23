/-
The Young morphism as one combination of braids.
-/
import Canon.Homfly.YoungIdempotent

/-!
# The Young morphism as one combination of braids

* `YoungDiagram.sum_content_eq`: the sum of the contents through the lengths of rows and columns.
* `Homfly.youngRows_comp_youngColumns`: `F_μ G_μ` is `s` to the minus sum of the contents times
  the combination `Homfly.aistonMortonSum`.
* `Homfly.youngMorphism_eq_braidSum`: the same for the Young morphism.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace YoungDiagram

/-- The sum of the column numbers of the cells is the sum of `r (r - 1) / 2` over the row
lengths `r`. -/
theorem sum_snd_eq_sum_choose_rowLen (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, (c.2 : ℤ) = ∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ) := by
  have hmap : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := fun c hc =>
    Finset.mem_range.2 (mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) hc))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show μ.cells.filter (fun c => c.1 = i) = μ.row i from rfl, row_eq_prod,
    Finset.sum_product, Finset.sum_singleton, Nat.choose_two_right, ← Finset.sum_range_id,
    Nat.cast_sum]

/-- The sum of the row numbers of the cells is the sum of `c (c - 1) / 2` over the column
lengths `c`. -/
theorem sum_fst_eq_sum_choose_colLen (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, (c.1 : ℤ) = ∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ) := by
  have h := μ.transpose.sum_snd_eq_sum_choose_rowLen
  simp only [colLen_transpose, rowLen_transpose] at h
  rw [← h]
  exact Finset.sum_nbij' Prod.swap Prod.swap (by simp [mem_transpose]) (by simp [mem_transpose])
    (by simp) (by simp) (by simp)

/-- The sum of the contents through the lengths of rows and columns. -/
theorem sum_content_eq (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1) =
      ∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ) -
        ∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ) := by
  rw [Finset.sum_sub_distrib, sum_snd_eq_sum_choose_rowLen, sum_fst_eq_sum_choose_colLen]

end YoungDiagram

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- `F_μ` followed by `G_μ` is one combination of braids. -/
theorem youngRows_comp_youngColumns (x s : kˣ) (X : C) (μ : YoungDiagram) :
    youngRows x s X μ ≫ youngColumns x s X μ =
      ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) •
        braidSumEnd k X μ.cells.card (aistonMortonSum x s μ) := by
  have h1 : ∀ b : Braid.BraidGroup μ.cells.card,
      braidSumEnd k X μ.cells.card (MonoidAlgebra.single b 1) =
        (BraidRep.rep X μ.cells.card b).hom := fun b => by
    rw [braidSumEnd, MonoidAlgebra.lift_single, one_smul]
    rfl
  rw [aistonMortonSum, map_mul, map_mul, map_mul, h1, h1, map_inv, youngRows, youngColumns,
    YoungDiagram.sum_content_eq, neg_sub, sub_eq_add_neg, zpow_add, Units.val_mul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  rfl

/-- The Young morphism is one combination of braids over the hook product. -/
theorem youngMorphism_eq_braidSum (x s : kˣ) (X : C) (μ : YoungDiagram) :
    youngMorphism x s X μ =
      ((hookProduct s μ)⁻¹ * ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k)) •
        braidSumEnd k X μ.cells.card (aistonMortonSum x s μ) := by
  rw [youngMorphism, youngRows_comp_youngColumns, smul_smul]

end Homfly

end

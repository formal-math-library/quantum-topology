/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Induction
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.SliceEntries
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.UpperSlice

/-!
# The positions inside of three blocks

On the points `(X, g, Y₁, Y₂)` with `X` and `g` block upper triangular for three blocks, the entries
of `X` below the diagonal, inside of the blocks, are coordinates with translations.  They vanish
where `X` is upper triangular.

## Main definitions

* `FurtherTheory.threeRoot`: the positions inside of the three blocks.

## Main results

* `FurtherTheory.exists_isEntryFamily_three`, `FurtherTheory.mem_upperFullLocus_three`
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky
open FurtherTheory.GSlice (SlicePoint)

namespace FurtherTheory

variable {a r n : ℕ} (h : a + r ≤ n)

/-- The positions inside of the three blocks. -/
def threeRoot : Root a 1 ⊕ Root r 1 ⊕ Root (n - (a + r)) 1 → Root n 1 :=
  Sum.elim (blockRoot (left_le h)) (Sum.elim (blockRoot h) (blockRoot (right_le h)))

theorem threeRoot_injective : Function.Injective (threeRoot h) := by
  refine (blockRoot _).injective.sumElim
    ((blockRoot h).injective.sumElim (blockRoot _).injective fun i j e => ?_) fun i j e => ?_
  · have h₁ := (mem_range_blockRoot h).1 ⟨i, e⟩
    have h₂ := (mem_range_blockRoot (right_le h)).1 ⟨j, rfl⟩
    have := (blockRoot (ℓ := 1) (right_le h) j).row_lt_col
    omega
  · have h₁ := (mem_range_blockRoot (left_le h)).1 ⟨i, rfl⟩
    have := (blockRoot (ℓ := 1) (left_le h) i).row_lt_col
    rcases j with j | j
    · have h₂ := (mem_range_blockRoot h).1 ⟨j, e.symm⟩
      omega
    · have h₂ := (mem_range_blockRoot (right_le h)).1 ⟨j, e.symm⟩
      omega

theorem mem_range_threeRoot {k : Root n 1} :
    k ∈ Set.range (threeRoot h) ↔ k ∉ outerRoots (threeBlocks a r) := by
  rw [mem_outerRoots_threeBlocks, not_not, threeRoot, Set.Sum.elim_range, Set.Sum.elim_range,
    Set.mem_union, Set.mem_union, mem_range_blockRoot, mem_range_blockRoot, mem_range_blockRoot]
  have := k.col.2
  omega

theorem map_threeRoot : Finset.univ.map ⟨threeRoot h, threeRoot_injective h⟩ =
    (outerRoots (n := n) (threeBlocks a r))ᶜ :=
  Finset.ext fun k => by simp [← mem_range_threeRoot h]

/-- A product over all positions is the product over the blocks and the positions outside. -/
theorem prod_threeRoot {M : Type*} [CommMonoid M] (f : Root n 1 → M) :
    (∏ i, f (threeRoot h i)) * ∏ k ∈ outerRoots (threeBlocks a r), f k = ∏ k, f k := by
  rw [← Finset.prod_compl_mul_prod (outerRoots (threeBlocks a r)), ← map_threeRoot h,
    Finset.prod_map]
  rfl

include h in
theorem card_threeRoot : Fintype.card (Root a 1 ⊕ Root r 1 ⊕ Root (n - (a + r)) 1) +
    (outerRoots (n := n) (threeBlocks a r)).card = Fintype.card (Root n 1) := by
  rw [← Finset.card_compl_add_card (outerRoots (threeBlocks a r)), ← map_threeRoot h,
    Finset.card_map, Finset.card_univ]

/-- The entries of `X` outside of the blocks vanish. -/
theorem X_eq_zero_of_notMem_range (z : (threeFullSpace a r n).Point) {k : Root n 1}
    (hk : k ∉ Set.range (threeRoot h)) : SlicePoint.X z.1 k.col k.row = 0 :=
  z.2.1 (Finset.mem_filter.1 (not_not.1 (mt (mem_range_threeRoot h).2 hk))).2

/-- Where `X` and `g` are block upper triangular, the entries of `X` below the diagonal, inside of
the blocks, are coordinates with translations. -/
theorem exists_isEntryFamily_three : ∃ k, IsEntryFamily (threeFullSpace a r n)
    (fun i => ((threeRoot h i).col - (threeRoot h i).row : ℕ))
    (fun i z => SlicePoint.X z.1 (threeRoot h i).col (threeRoot h i).row) k
    fun i => sliceCharacter (threeRoot h i) :=
  ⟨fun i z t => ⟨moveX (threeRoot h i) z.1 t, z.2.1.add (blockTriangular_single (not_lt.1 fun hlt =>
      (mem_range_threeRoot h).1 ⟨i, rfl⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)) t), z.2.2⟩,
    isEntryFamily_slice (Z := threeFullSpace a r n) Subtype.val_injective (fun _ _ => rfl)
      (fun _ => ⟨fun ⟨b, hb, e⟩ => ⟨b, hb, fun z => congrFun e.symm z⟩,
        fun ⟨b, hb, e⟩ => ⟨b, hb, (funext e).symm⟩⟩)
      (threeRoot_injective h) (fun _ _ _ => rfl)
      fun _ z _ _ _ hb => X_eq_zero_of_notMem_range h z hb⟩

theorem mem_upperFullLocus_three {z : (threeFullSpace a r n).Point} :
    z ∈ upperFullLocus (threeBlocks a r) (monotone_threeBlocks a r) ↔
      ∀ i, SlicePoint.X z.1 (threeRoot h i).col (threeRoot h i).row = 0 := by
  refine ⟨fun hz i => hz (threeRoot h i).row_lt_col, fun hz i j hij => ?_⟩
  by_cases hk : (⟨0, j, i, hij⟩ : Root n 1) ∈ Set.range (threeRoot h)
  · obtain ⟨k, hk⟩ := hk
    simpa [hk] using hz k
  · exact X_eq_zero_of_notMem_range h z hk

end FurtherTheory

end

import Canon.Lemmas.GarsideBaxter.DualBraid.NoncrossingSubspace

/-!
# The noncrossing partitions in the space of vectors with sum zero

The subspaces of partitions lie in the space `SumZero K n` of the vectors with sum zero, where
the one-block partition is everything. The set `ncSubspaces K n` of the subspaces of noncrossing
partitions is the poset whose weighted flags form the orthoscheme cone. A leaf pair gives a line
and a complementary hyperplane that move this set into itself.

* `GarsideBaxter.DualBraid.SumZero`, `GarsideBaxter.DualBraid.blockSubspace`,
  `GarsideBaxter.DualBraid.ncSubspaces`: the space, the subspaces and the poset.
* `GarsideBaxter.DualBraid.sup_leaf_mem`, `GarsideBaxter.DualBraid.inf_leaf_mem`: the moves.
* `GarsideBaxter.DualBraid.isCompl_leaf`: the line and the hyperplane of a leaf pair.
-/

namespace GarsideBaxter.DualBraid

open Graph.Transfer (merge detach IsAlone)

variable (K : Type*) [Field K] {n : ℕ}

/-- The vectors with sum zero. -/
abbrev SumZero (K : Type*) [Field K] (n : ℕ) : Type _ :=
  ↥(partitionSubspace K (⊤ : Setoid (Fin n)))

/-- The subspace of a partition, inside the vectors with sum zero. -/
noncomputable def blockSubspace (r : Setoid (Fin n)) : Submodule K (SumZero K n) :=
  (partitionSubspace K r).comap (Submodule.subtype _)

/-- The subspaces of the noncrossing partitions. -/
def ncSubspaces (n : ℕ) : Set (Submodule K (SumZero K n)) :=
  blockSubspace K '' {r : Setoid (Fin n) | r.IsNoncrossing}

variable {K}

/-- The subspace of a partition as vectors. -/
theorem map_blockSubspace (r : Setoid (Fin n)) :
    (blockSubspace K r).map (Submodule.subtype _) = partitionSubspace K r := by
  rw [blockSubspace, Submodule.map_comap_subtype,
    inf_eq_right.2 (partitionSubspace_le_iff.2 (le_top : r ≤ ⊤))]

/-- Refinement is inclusion. -/
theorem blockSubspace_le_iff {r p : Setoid (Fin n)} :
    blockSubspace K r ≤ blockSubspace K p ↔ r ≤ p := by
  rw [← Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _), map_blockSubspace,
    map_blockSubspace, partitionSubspace_le_iff]

/-- The one-block partition gives the whole space. -/
theorem blockSubspace_top : blockSubspace K (⊤ : Setoid (Fin n)) = ⊤ :=
  Submodule.comap_subtype_self _

/-- The discrete partition gives zero. -/
theorem blockSubspace_bot : blockSubspace K (⊥ : Setoid (Fin n)) = ⊥ := by
  rw [blockSubspace, partitionSubspace_bot, Submodule.comap_bot, Submodule.ker_subtype]

/-- Joins go to sums. -/
theorem blockSubspace_sup (r p : Setoid (Fin n)) :
    blockSubspace K (r ⊔ p) = blockSubspace K r ⊔ blockSubspace K p :=
  Submodule.map_injective_of_injective (Submodule.injective_subtype _) <| by
    rw [Submodule.map_sup, map_blockSubspace, map_blockSubspace, map_blockSubspace,
      partitionSubspace_sup]

/-- The dimension is the number of points less the number of blocks. -/
theorem finrank_blockSubspace_add (r : Setoid (Fin n)) :
    Module.finrank K (blockSubspace K r) + numClasses r = n := by
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (Submodule.injective_subtype _) (blockSubspace K r)), map_blockSubspace,
    finrank_partitionSubspace_add, Fintype.card_fin]

/-- A noncrossing partition gives a point of the poset. -/
theorem blockSubspace_mem {r : Setoid (Fin n)} (hr : r.IsNoncrossing) :
    blockSubspace K r ∈ ncSubspaces K n :=
  Set.mem_image_of_mem _ hr

/-- Zero and the whole space belong to the poset. -/
theorem bot_top_mem_ncSubspaces :
    (⊥ : Submodule K (SumZero K n)) ∈ ncSubspaces K n ∧
      (⊤ : Submodule K (SumZero K n)) ∈ ncSubspaces K n :=
  ⟨blockSubspace_bot (K := K) ▸ blockSubspace_mem isNoncrossing_bot,
    blockSubspace_top (K := K) ▸ blockSubspace_mem Graph.Transfer.isNoncrossing_top⟩

/-- The hyperplane of an isolated point cuts out the partition with the point taken out. -/
theorem blockSubspace_detach (r : Setoid (Fin n)) (i : Fin n) :
    blockSubspace K (detach r i) = blockSubspace K r ⊓ blockSubspace K (detach ⊤ i) := by
  rw [blockSubspace, partitionSubspace_detach, Submodule.comap_inf]
  rfl

/-- The line of a pair inside a subspace. -/
theorem leaf_le_iff {r : Setoid (Fin n)} {i j : Fin n} :
    blockSubspace K (merge ⊥ i j) ≤ blockSubspace K r ↔ r i j := by
  rw [blockSubspace_le_iff]
  exact ⟨fun h => h (merge_rel i j ⊥), fun h => merge_le bot_le h⟩

/-- A subspace inside the hyperplane of an isolated point. -/
theorem le_hyperplane_iff {r : Setoid (Fin n)} {i : Fin n} :
    blockSubspace K r ≤ blockSubspace K (detach ⊤ i) ↔ IsAlone r i := by
  rw [blockSubspace_le_iff]
  refine ⟨fun h a ha => ?_, le_detach le_top⟩
  rcases h ha with e | ⟨-, e, -⟩
  exacts [e, absurd rfl e]

/-- The line and the hyperplane of a pair are complementary. -/
theorem isCompl_leaf {i j : Fin n} (hij : i ≠ j) :
    IsCompl (blockSubspace K (merge (⊥ : Setoid (Fin n)) i j))
      (blockSubspace K (detach (⊤ : Setoid (Fin n)) i)) := by
  constructor
  · rw [disjoint_iff, ← blockSubspace_detach, ← blockSubspace_bot]
    refine congrArg _ (bot_unique fun a b h => ?_)
    rcases h with rfl | ⟨ha, hb, h⟩
    · exact Setoid.refl' _ a
    rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [h, absurd (h : a = i) ha, absurd (h' : i = b).symm hb]
  · rw [codisjoint_iff, ← blockSubspace_sup, ← blockSubspace_top]
    refine congrArg _ (top_unique ?_)
    conv_lhs => rw [← merge_detach hij.symm (show (⊤ : Setoid (Fin n)) i j from trivial)]
    exact merge_le le_sup_right ((le_sup_left : merge ⊥ i j ≤ _) (merge_rel i j ⊥))

/-- Adding the line of two neighbours keeps the poset. -/
theorem sup_leaf_mem {W : Submodule K (SumZero K n)} (hW : W ∈ ncSubspaces K n) {i j : Fin n}
    (hij : (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) :
    W ⊔ blockSubspace K (merge ⊥ i j) ∈ ncSubspaces K n := by
  obtain ⟨r, hr, rfl⟩ := hW
  refine ⟨merge r i j, isNoncrossing_merge hr hij, ?_⟩
  rw [← blockSubspace_sup]
  refine congrArg _ (le_antisymm (merge_le le_sup_left ?_)
    (sup_le (le_merge i j r) (merge_le bot_le (merge_rel i j r))))
  exact (le_sup_right : merge ⊥ i j ≤ _) (merge_rel i j ⊥)

/-- Meeting the hyperplane of an isolated point keeps the poset. -/
theorem inf_leaf_mem {W : Submodule K (SumZero K n)} (hW : W ∈ ncSubspaces K n) (i : Fin n) :
    W ⊓ blockSubspace K (detach ⊤ i) ∈ ncSubspaces K n := by
  obtain ⟨r, hr, rfl⟩ := hW
  rw [← blockSubspace_detach]
  exact blockSubspace_mem (Graph.Transfer.IsNoncrossing.detach hr i)

end GarsideBaxter.DualBraid

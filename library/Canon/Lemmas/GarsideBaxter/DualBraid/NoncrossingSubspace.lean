import Canon.Lemmas.GarsideBaxter.DualBraid.NoncrossingMoves
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Partitions as subspaces

A partition goes to the space of the vectors whose sums over its blocks vanish. This embeds the
partitions, ordered by refinement, into the subspaces, turns joins into sums, and sends a
partition of `n` points with `b` blocks to a subspace of dimension `n - b`.

* `GarsideBaxter.DualBraid.partitionSubspace`: the subspace of a partition.
* `GarsideBaxter.DualBraid.finrank_partitionSubspace_add`: its dimension.
-/

namespace GarsideBaxter.DualBraid

open Graph.Transfer (merge detach IsAlone)

variable {α : Type*} {K : Type*} [Field K]

section

variable [Fintype α]

/-- The sums of a vector over the blocks of a partition. -/
noncomputable def blockSums (K : Type*) [Field K] (r : Setoid α) :
    (α → K) →ₗ[K] Quotient r → K :=
  open Classical in LinearMap.pi fun q =>
    ∑ x ∈ Finset.univ.filter (fun x => Quotient.mk r x = q), LinearMap.proj x

/-- The space of the vectors whose sums over the blocks vanish. -/
noncomputable def partitionSubspace (K : Type*) [Field K] (r : Setoid α) : Submodule K (α → K) :=
  LinearMap.ker (blockSums K r)

open Classical in
/-- The sums over the blocks, at one block. -/
theorem blockSums_apply (r : Setoid α) (f : α → K) (q : Quotient r) :
    blockSums K r f q = ∑ x ∈ Finset.univ.filter (fun x => Quotient.mk r x = q), f x := by
  simp [blockSums]

/-- Every family of block sums occurs. -/
theorem blockSums_surjective (r : Setoid α) : Function.Surjective (blockSums K r) := by
  classical
  intro g
  refine ⟨fun x => if (Quotient.mk r x).out = x then g (Quotient.mk r x) else 0, funext fun q => ?_⟩
  rw [blockSums_apply, Finset.sum_eq_single q.out]
  · rw [q.out_eq, if_pos rfl]
  · intro x hx hne
    rw [(Finset.mem_filter.1 hx).2, if_neg hne.symm]
  · intro h
    exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, q.out_eq⟩)).elim

/-- **The dimension of the subspace of a partition** is the number of points less the number of
blocks. -/
theorem finrank_partitionSubspace_add (r : Setoid α) :
    Module.finrank K (partitionSubspace K r) + numClasses r = Fintype.card α := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (blockSums K r)
  rw [LinearMap.range_eq_top.2 (blockSums_surjective r), finrank_top, Module.finrank_pi,
    Module.finrank_pi, ← Nat.card_eq_fintype_card (α := Quotient r)] at h
  rw [← h, add_comm]
  rfl

/-- A vector in the subspace of a partition vanishes at a point that is alone. -/
theorem apply_eq_zero_of_isAlone {r : Setoid α} {f : α → K} (hf : f ∈ partitionSubspace K r)
    {i : α} (h : IsAlone r i) : f i = 0 := by
  classical
  have e := congrFun (LinearMap.mem_ker.1 hf) (Quotient.mk r i)
  rw [blockSums_apply, Pi.zero_apply, Finset.sum_eq_single i] at e
  · exact e
  · exact fun x hx hne => absurd (h x (Quotient.exact (Finset.mem_filter.1 hx).2)) hne
  · simp

/-- The difference of two unit vectors. -/
noncomputable def edgeVector (K : Type*) [Field K] (a b : α) : α → K :=
  open Classical in Pi.single a 1 - Pi.single b 1

/-- The difference vector of two points lies in the subspace exactly when they share a block. -/
theorem edgeVector_mem_iff (r : Setoid α) (a b : α) :
    edgeVector K a b ∈ partitionSubspace K r ↔ r a b := by
  classical
  have e : ∀ q, blockSums K r (edgeVector K a b) q =
      (if Quotient.mk r a = q then 1 else 0) - (if Quotient.mk r b = q then 1 else 0) := by
    intro q
    simp [blockSums_apply, edgeVector, Pi.single_apply, Finset.sum_sub_distrib]
  rw [partitionSubspace, LinearMap.mem_ker]
  refine ⟨fun h => ?_, fun h => funext fun q => ?_⟩
  · have := congrFun h (Quotient.mk r a)
    rw [e, if_pos rfl, Pi.zero_apply] at this
    split_ifs at this with hb
    · exact r.symm (Quotient.exact hb)
    · simp at this
  · rw [e, Quotient.sound h, sub_self, Pi.zero_apply]

/-- The subspace of a partition is spanned by the differences inside blocks. -/
theorem partitionSubspace_le {r : Setoid α} {W : Submodule K (α → K)}
    (h : ∀ a b, r a b → edgeVector K a b ∈ W) : partitionSubspace K r ≤ W := by
  classical
  intro f hf
  have e : f = ∑ x, f x • edgeVector K x (Quotient.mk r x).out := by
    funext a
    simp only [edgeVector, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    by_cases ha : (Quotient.mk r a).out = a
    · have e : (fun x => if a = (Quotient.mk r x).out then f x else 0) =
          fun x => if Quotient.mk r x = Quotient.mk r a then f x else 0 := by
        funext x
        refine if_congr ⟨fun hx => ?_, fun hx => ?_⟩ rfl rfl
        · rw [hx, Quotient.out_eq]
        · rw [hx, ha]
      rw [e, ← Finset.sum_filter, ← blockSums_apply]
      simp [LinearMap.mem_ker.1 hf]
    · rw [Finset.sum_eq_zero fun x _ => if_neg fun hx => ha ?_, sub_zero]
      rw [hx, Quotient.out_eq]
  rw [e]
  exact Submodule.sum_mem _ fun x _ =>
    W.smul_mem _ (h _ _ (r.symm (Quotient.mk_out (s := r) x)))

/-- **Refinement is inclusion of the subspaces.** -/
theorem partitionSubspace_le_iff {r p : Setoid α} :
    partitionSubspace K r ≤ partitionSubspace K p ↔ r ≤ p := by
  refine ⟨fun h x y hxy => ?_, fun h => partitionSubspace_le fun a b hab => ?_⟩
  · exact (edgeVector_mem_iff p x y).1 (h ((edgeVector_mem_iff r x y).2 hxy))
  · exact (edgeVector_mem_iff p a b).2 (h hab)

/-- Different partitions have different subspaces. -/
theorem partitionSubspace_injective :
    Function.Injective (partitionSubspace K : Setoid α → Submodule K (α → K)) :=
  fun _ _ h => le_antisymm (partitionSubspace_le_iff.1 h.le) (partitionSubspace_le_iff.1 h.ge)

/-- The discrete partition gives the zero subspace. -/
theorem partitionSubspace_bot : partitionSubspace K (⊥ : Setoid α) = ⊥ :=
  bot_unique <| partitionSubspace_le fun a b h => by
    rw [show a = b from h]
    simp [edgeVector]

/-- **Joins of partitions go to sums of subspaces.** -/
theorem partitionSubspace_sup (r p : Setoid α) :
    partitionSubspace K (r ⊔ p) = partitionSubspace K r ⊔ partitionSubspace K p := by
  refine le_antisymm (partitionSubspace_le fun a b hab => ?_)
    (sup_le (partitionSubspace_le_iff.2 le_sup_left) (partitionSubspace_le_iff.2 le_sup_right))
  let s : Setoid α :=
    { r := fun a b => edgeVector K a b ∈ partitionSubspace K r ⊔ partitionSubspace K p
      iseqv :=
        { refl := fun a => by simp [edgeVector]
          symm := fun {a b} h => by
            simpa [edgeVector] using neg_mem h
          trans := fun {a b c} h h' => by
            simpa [edgeVector] using add_mem h h' } }
  have hs : r ⊔ p ≤ s := sup_le
    (fun a b h => Submodule.mem_sup_left ((edgeVector_mem_iff r a b).2 h))
    (fun a b h => Submodule.mem_sup_right ((edgeVector_mem_iff p a b).2 h))
  exact hs hab

/-- The vectors in the subspace of a partition that vanish at a point and lie in the subspace of
the partition with only that point apart are those of the partition with the point taken out. -/
theorem partitionSubspace_detach (r : Setoid α) (i : α) :
    partitionSubspace K (detach r i) =
      partitionSubspace K r ⊓ partitionSubspace K (detach ⊤ i) := by
  classical
  refine le_antisymm (le_inf (partitionSubspace_le_iff.2 (detach_le r i))
    (partitionSubspace_le fun a b hab => (edgeVector_mem_iff _ a b).2 ?_)) fun f hf => ?_
  · rcases hab with rfl | ⟨ha, hb, -⟩
    exacts [Setoid.refl' _ _, Or.inr ⟨ha, hb, trivial⟩]
  obtain ⟨h₁, h₂⟩ := hf
  have fi : f i = 0 := apply_eq_zero_of_isAlone h₂ fun x hx => by
    rcases hx with e | ⟨-, e, -⟩
    exacts [e, absurd rfl e]
  simp only [partitionSubspace, SetLike.mem_coe, LinearMap.mem_ker] at h₁
  rw [partitionSubspace, LinearMap.mem_ker]
  funext q
  induction q using Quotient.inductionOn' with | _ a
  rw [blockSums_apply, Pi.zero_apply]
  by_cases ha : a = i
  · refine Finset.sum_eq_zero fun x hx => ?_
    rcases Quotient.exact (Finset.mem_filter.1 hx).2 with e | ⟨-, e, -⟩
    exacts [by rw [e, ha, fi], absurd ha e]
  · rw [← (congrFun h₁ (Quotient.mk r a)).trans (Pi.zero_apply _), blockSums_apply]
    refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Quotient.sound (detach_le r i (Quotient.exact (Finset.mem_filter.1 hx).2))⟩
    · rcases eq_or_ne x i with rfl | hxi
      · exact fi
      · refine (hx' (Finset.mem_filter.2 ⟨Finset.mem_univ _, Quotient.sound ?_⟩)).elim
        exact Or.inr ⟨hxi, ha, Quotient.exact (Finset.mem_filter.1 hx).2⟩

end

end GarsideBaxter.DualBraid

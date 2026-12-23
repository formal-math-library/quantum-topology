import Canon.Lemmas.RootSystem.TypeALevelWeights
import Canon.Other.Proofs.QuantumInvariant.WRT.SUn

/-!
# Dominant weights of a level for the special linear Lie algebras

`QuantumGroup.CartanDatum.levelWeights C K` is the set of the dominant weights of level at most `K`
of the Cartan datum `C` of a simple Lie algebra: the bound is on the pairing with the coroot of the
highest root. `Canon.CartanDatum.levelWeights n k` is the finite set of the tuples of `n - 1`
natural numbers with sum at most `k`. For `n ≥ 2` these are the same weights of `sl_n`, whose Cartan
datum is that of type `A_(n-1)`.

## Main results

* `Published.Links.LevelWeights.levelWeights_eq`: the two sets agree for `n ≥ 2`.
* `Published.Links.LevelWeights.levelWeights_eq_empty`,
  `Published.Links.LevelWeights.levelWeights_eq_singleton`: for `n ≤ 1`, where no simple Lie algebra
  is meant, the first set is empty and the second one holds the empty tuple.
-/

namespace Published.Links.LevelWeights

open QuantumGroup

variable {n k : ℕ}

/-- A tuple of natural numbers is in `Canon.CartanDatum.levelWeights n k` when its sum is at most
`k`. -/
theorem mem_levelWeights_iff {w : Fin (n - 1) → ℕ} :
    w ∈ Canon.CartanDatum.levelWeights n k ↔ ∑ i, w i ≤ k := by
  simp only [Canon.CartanDatum.levelWeights, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le ((Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans h)

/-- For `n ≥ 2`, the weights `QuantumGroup.CartanDatum.levelWeights` of level at most `k` of the
Cartan datum of `sl_n` are the tuples in `Canon.CartanDatum.levelWeights n k`. -/
theorem levelWeights_eq (hn : 2 ≤ n) :
    (CartanDatum.typeA (n - 1)).levelWeights k =
      (fun w i => (w i : ℤ)) '' (Canon.CartanDatum.levelWeights n k : Set (Fin (n - 1) → ℕ)) := by
  ext x
  rw [CartanDatum.mem_levelWeights_typeA_iff (by omega), Set.mem_image]
  constructor
  · rintro ⟨hx, hk⟩
    lift x to Fin (n - 1) → ℕ using hx
    refine ⟨x, mem_levelWeights_iff.2 (Nat.cast_le (α := ℤ).1 ?_), rfl⟩
    rwa [Nat.cast_sum]
  · rintro ⟨w, hw, rfl⟩
    have h := Nat.cast_le (α := ℤ).2 (mem_levelWeights_iff.1 hw)
    rw [Nat.cast_sum] at h
    exact ⟨fun i => Int.natCast_nonneg _, h⟩

/-- For `n ≤ 1` the Cartan datum of type `A_(n-1)` has no simple root, and
`QuantumGroup.CartanDatum.levelWeights` has no weights for it. -/
theorem levelWeights_eq_empty (hn : n ≤ 1) : (CartanDatum.typeA (n - 1)).levelWeights k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => by
    obtain ⟨i⟩ := hx.2.1.1
    have := i.2
    omega

/-- For `n ≤ 1` the only member of `Canon.CartanDatum.levelWeights n k` is the empty tuple. -/
theorem levelWeights_eq_singleton (hn : n ≤ 1) : Canon.CartanDatum.levelWeights n k = {0} := by
  have : IsEmpty (Fin (n - 1)) := by
    rw [Nat.sub_eq_zero_of_le hn]
    infer_instance
  ext w
  simp [mem_levelWeights_iff, Subsingleton.elim w 0]

end Published.Links.LevelWeights

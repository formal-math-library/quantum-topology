import Canon.Lemmas.Links2.LocalCoefficients.Reversal
import Canon.Published2.LocalCoefficients.DualityMap

/-!
# Classes of chains with reversed simplices

Reversing the order of the vertices of all simplices, with the sign of this permutation, does not
change the relative homology class of a cycle, the relative cohomology class of a cocycle, or the
duality map of a chain.

## Main definitions

* `Published2.LocalCoefficients.reverse`, `Published2.LocalCoefficients.coreverse`: the reversal of
  chains and cochains.

## Main results

* `Published2.LocalCoefficients.relativeCycleClass_reverse`: the class of a cycle.
* `Published2.LocalCoefficients.relativeCocycleClass_coreverse`: the class of a cocycle.
* `Published2.LocalCoefficients.dualityMap_reverse`: the duality map.
* `Published2.LocalCoefficients.dualityMap_eq_of_boundary`: homologous chains have the same one.
-/

universe u v w w'

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- A simplex with one vertex does not change. -/
theorem along_rev_zero (c : Chain L 0) : along L (simplexMap Fin.rev) c = c := by
  rw [show (Fin.rev : Fin (0 + 1) → Fin (0 + 1)) = id from
    funext fun _ => Subsingleton.elim (α := Fin 1) _ _,
    simplexMap_id, along_id, LinearMap.id_apply]

/-- A simplex with one vertex does not change, for cochains. -/
theorem coalong_rev_zero (c : Cochain L 0) : coalong L (simplexMap Fin.rev) c = c := by
  rw [show (Fin.rev : Fin (0 + 1) → Fin (0 + 1)) = id from
    funext fun _ => Subsingleton.elim (α := Fin 1) _ _,
    simplexMap_id, coalong_id, LinearMap.id_apply]

/-- The chain with reversed simplices, with the sign of the reversal. -/
def reverse (n : ℕ) : Chain L n →ₗ[R] Chain L n :=
  reversalSign n • along L (simplexMap Fin.rev)

/-- The cochain with reversed simplices, with the sign of the reversal. -/
def coreverse (n : ℕ) : Cochain L n →ₗ[R] Cochain L n :=
  reversalSign n • coalong L (simplexMap Fin.rev)

variable {L} {A : Set X} {n : ℕ}

/-- The homotopy preserves the chains of a subspace. -/
theorem reversalHomotopy_mem {c : Chain L n} (hc : c ∈ chainsIn L A n) :
    reversalHomotopy L n c ∈ chainsIn L A (n + 1) := by
  rw [reversalHomotopy, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => zsmul_mem (along_mem_chainsIn _ hc) _

/-- The homotopy preserves relative cochains. -/
theorem coreversalHomotopy_mem {c : Cochain L (n + 1)} (hc : c ∈ relativeCochains L A (n + 1)) :
    coreversalHomotopy L n c ∈ relativeCochains L A n := by
  rw [coreversalHomotopy, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  intro σ hσ
  rw [coalong_apply, hc _ ((Set.range_comp_subset_range _ σ).trans hσ), map_zero]

/-- In positive degrees a reversed chain differs from the chain by the homotopy. -/
theorem reverse_succ (c : Chain L (n + 1)) : reverse L (n + 1) c =
    c + (reversalHomotopy L n (boundary L n c) +
      boundary L (n + 1) (reversalHomotopy L (n + 1) c)) := by
  rw [boundary_reversalHomotopy, add_sub_cancel]
  rfl

/-- In positive degrees a reversed cocycle differs from the cocycle by a coboundary. -/
theorem coreverse_succ {c : Cochain L (n + 1)} (hc : coboundary L (n + 1) c = 0) :
    coreverse L (n + 1) c = c + coboundary L n (coreversalHomotopy L n c) := by
  have h := coboundary_coreversalHomotopy L n c
  rw [hc, map_zero, add_zero] at h
  rw [h, add_sub_cancel]
  rfl

/-- A reversed relative cycle is a relative cycle. -/
theorem reverse_mem_relativeCycles {c : Chain L n} (hc : c ∈ relativeCycles L A n) :
    reverse L n c ∈ relativeCycles L A n := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary L n _ ∈ chainsIn L A n
    rw [reverse_succ, map_add, map_add, ← LinearMap.comp_apply (boundary L n) (boundary L (n + 1)),
      boundary_comp_boundary, LinearMap.zero_apply, add_zero]
    exact add_mem hc (boundary_mem_chainsIn (reversalHomotopy_mem hc))

/-- A relative cycle and its reversal have the same class. -/
theorem relativeCycleClass_reverse {c : Chain L n} (hc : c ∈ relativeCycles L A n) :
    relativeCycleClass L A n ⟨reverse L n c, reverse_mem_relativeCycles hc⟩ =
      relativeCycleClass L A n ⟨c, hc⟩ := by
  rw [← sub_eq_zero, ← map_sub, relativeCycleClass_eq_zero_iff]
  cases n with
  | zero =>
    have h : reverse L 0 c = c := (one_smul ℤ _).trans (along_rev_zero L c)
    refine ⟨0, ?_⟩
    rw [map_zero, zero_sub, neg_mem_iff]
    exact (congrArg (· ∈ chainsIn L A 0) (sub_eq_zero.2 h)).mpr (zero_mem _)
  | succ n =>
    have h : boundary L (n + 1) (reversalHomotopy L (n + 1) c) - (reverse L (n + 1) c - c) =
        -reversalHomotopy L n (boundary L n c) := by
      rw [reverse_succ]
      abel
    exact ⟨reversalHomotopy L (n + 1) c, h ▸ neg_mem (reversalHomotopy_mem hc)⟩

/-- A reversed relative cocycle is a relative cocycle. -/
theorem coreverse_mem_relativeCocycles {c : Cochain L n} (hc : c ∈ relativeCocycles L A n) :
    coreverse L n c ∈ relativeCocycles L A n := by
  refine ⟨zsmul_mem ?_ _, LinearMap.mem_ker.2 ?_⟩
  · intro σ hσ
    have h := hc.1 (σ.comp (simplexMap Fin.rev)) ((Set.range_comp_subset_range _ σ).trans hσ)
    rw [coalong_apply, h, map_zero]
  · cases n with
    | zero => exact (congrArg _ ((one_smul ℤ _).trans (coalong_rev_zero L c))).trans hc.2
    | succ n =>
      rw [coreverse_succ hc.2, map_add, LinearMap.mem_ker.1 hc.2, zero_add,
        ← LinearMap.comp_apply, coboundary_comp_coboundary, LinearMap.zero_apply]

/-- A relative cocycle and its reversal have the same class. -/
theorem relativeCocycleClass_coreverse {c : Cochain L n} (hc : c ∈ relativeCocycles L A n) :
    relativeCocycleClass L A n ⟨coreverse L n c, coreverse_mem_relativeCocycles hc⟩ =
      relativeCocycleClass L A n ⟨c, hc⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  cases n with
  | zero =>
    refine (relativeCocycleClass_zero_eq_zero_iff L A _).2 ?_
    exact sub_eq_zero.2 ((one_smul ℤ _).trans (coalong_rev_zero L c))
  | succ n =>
    refine (relativeCocycleClass_succ_eq_zero_iff L A _).2
      ⟨coreversalHomotopy L n c, coreversalHomotopy_mem hc.1, ?_⟩
    exact eq_sub_of_add_eq' (coreverse_succ hc.2).symm

section Duality

variable {M : LocalSystem.{u, v, w'} R X} {S T : Set X} {p q : ℕ} (h : p + q = n)

variable (L) in
/-- The duality map sends the class of a cocycle to the class of its cap product with the chain. -/
theorem dualityMap_relativeCocycleClass (z : triadCycles M S T n) (c : relativeCocycles L S q) :
    dualityMap L h z (relativeCocycleClass L S q c) =
      relativeCycleClass (tensor L M) T p ⟨cap L M h c z, cap_mem_relativeCycles h z.2 c.2⟩ :=
  Algebra.factor_apply ..

variable (L) in
/-- The duality map does not change when a boundary and chains of the two subspaces are added to
the chain. -/
theorem dualityMap_eq_of_boundary {z z' : triadCycles M S T n} (w : Chain M (n + 1))
    (hw : boundary M n w - (z - z') ∈ chainsIn M S n ⊔ chainsIn M T n) :
    dualityMap L h z = dualityMap L h z' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass L S q x
  rw [dualityMap_relativeCocycleClass, dualityMap_relativeCocycleClass, ← sub_eq_zero, ← map_sub,
    relativeCycleClass_eq_zero_iff]
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 hw
  refine ⟨cap L M (p := p + 1) (q := q) (by omega) c w, ?_⟩
  have e' : cap L M h c (boundary M n w) - (cap L M h c z - cap L M h c z') = cap L M h c t := by
    rw [← map_sub, ← map_sub, ← e, map_add, cap_eq_zero h c.2.1 hs, zero_add]
  rw [boundary_cap, LinearMap.mem_ker.1 c.2.2, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  exact (congrArg (· ∈ _) e').mpr (cap_mem_chainsIn h _ ht)

/-- The homotopy preserves the sums of chains of two subspaces. -/
theorem reversalHomotopy_mem_sup {z : Chain M n} (hz : z ∈ chainsIn M S n ⊔ chainsIn M T n) :
    reversalHomotopy M n z ∈ chainsIn M S (n + 1) ⊔ chainsIn M T (n + 1) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]
  exact Submodule.add_mem_sup (reversalHomotopy_mem hs) (reversalHomotopy_mem ht)

/-- The reversal of a cycle relative to two subspaces is one. -/
theorem reverse_mem_triadCycles {z : Chain M n} (hz : z ∈ triadCycles M S T n) :
    reverse M n z ∈ triadCycles M S T n := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary M n _ ∈ chainsIn M S n ⊔ chainsIn M T n
    rw [reverse_succ, map_add, map_add, ← LinearMap.comp_apply (boundary M n) (boundary M (n + 1)),
      boundary_comp_boundary, LinearMap.zero_apply, add_zero]
    obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 (reversalHomotopy_mem_sup hz)
    rw [← e, map_add]
    exact add_mem hz (Submodule.add_mem_sup (boundary_mem_chainsIn hs) (boundary_mem_chainsIn ht))

variable (L) in
/-- A chain and its reversal have the same duality map. -/
theorem dualityMap_reverse {z : Chain M n} (hz : z ∈ triadCycles M S T n) :
    dualityMap L h ⟨reverse M n z, reverse_mem_triadCycles hz⟩ = dualityMap L h ⟨z, hz⟩ := by
  cases n with
  | zero =>
    exact congrArg (dualityMap L h) (Subtype.ext ((one_smul ℤ _).trans (along_rev_zero M z)))
  | succ n =>
    have e : boundary M (n + 1) (reversalHomotopy M (n + 1) z) - (reverse M (n + 1) z - z) =
        -reversalHomotopy M n (boundary M n z) := by
      rw [reverse_succ]
      abel
    exact dualityMap_eq_of_boundary L h (reversalHomotopy M (n + 1) z)
      ((congrArg (· ∈ _) e).mpr (neg_mem (reversalHomotopy_mem_sup hz)))

end Duality

end Published2.LocalCoefficients

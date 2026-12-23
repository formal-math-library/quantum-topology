import Canon.Lasagna.CablingDirectedSystem
import Mathlib.GroupTheory.Perm.Finite

/-!
# Permutations of similarly oriented parallels

The parabolic subgroup of the permutations of the parallels of a cable permutes the parallels of
either direction among themselves.

## Main results

* `Lasagna.mem_parabolicSubgroup_iff_mapsTo`
-/

namespace Lasagna

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The parabolic subgroup** of a cable consists of the permutations of its parallels that permute
the similarly oriented ones of every component among themselves. -/
theorem mem_parabolicSubgroup_iff_mapsTo {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))} :
    σ ∈ parabolicSubgroup k ↔ ∀ i, Set.MapsTo (σ i) (Set.range Sum.inl) (Set.range Sum.inl) ∧
      Set.MapsTo (σ i) (Set.range Sum.inr) (Set.range Sum.inr) := by
  refine ⟨fun h i => ?_, fun h i _ => Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (h i).1⟩
  obtain ⟨τ, hτ⟩ := h i trivial
  rw [← hτ]
  exact ⟨Set.forall_mem_range.2 fun a => ⟨τ.1 a, rfl⟩, Set.forall_mem_range.2 fun a => ⟨τ.2 a, rfl⟩⟩

end Lasagna

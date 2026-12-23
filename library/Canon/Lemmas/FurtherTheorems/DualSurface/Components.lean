import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeEuler
import Canon.Surface.ChiMinus

/-!
# Surfaces without components of negative Euler characteristic

The complexity `χ₋` of a compact orientable surface adds up `max (-χ) 0` over the components.  So it
vanishes exactly when every component has non-negative Euler characteristic.

## Main result

* `FurtherTheorems.DualSurface.hasChiMinus_zero_iff`
-/

open Set AlgebraicTopology

namespace FurtherTheorems.DualSurface

/-- The connected components of a space that is a disjoint union of connected open pieces are the
pieces. -/
theorem connectedComponent_eq_of_mem {X ι : Type*} [TopologicalSpace X] {C : ι → Set X}
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = univ) (hconn : ∀ j, IsPreconnected (C j)) {j : ι} {x : X} (hx : x ∈ C j) :
    connectedComponent x = C j := by
  refine Subset.antisymm (IsClopen.connectedComponent_subset ⟨?_, hopen j⟩ hx)
    ((hconn j).subset_connectedComponent hx)
  have h : C j = (⋃ i : {i // i ≠ j}, C i)ᶜ := by
    ext y
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.superset (mem_univ y))
    simp only [mem_compl_iff, mem_iUnion, Subtype.exists, not_exists, exists_prop, not_and]
    refine ⟨fun hy i hij hyi => disjoint_left.1 (hdisj hij) hyi hy, fun h => ?_⟩
    by_cases hij : i = j
    · exact hij ▸ hi
    · exact absurd hi (h i hij)
  rw [h]
  exact (isOpen_iUnion fun i : {i // i ≠ j} => hopen i).isClosed_compl

/-- **Complexity zero.**  A compact orientable surface has complexity `χ₋ = 0` exactly when each of
its components has non-negative Euler characteristic. -/
theorem hasChiMinus_zero_iff {S : Type} [TopologicalSpace S] :
    Surface.HasChiMinus S 0 ↔ (∃ c, Surface.HasChiMinus S c) ∧
      ∀ s : S, 0 ≤ eulerCharacteristic (connectedComponent s) := by
  have key : ∀ {k : ℕ} {C : Fin k → Set S} {g n : Fin k → ℕ}, (∀ j, IsOpen (C j)) →
      Pairwise (fun i j => Disjoint (C i) (C j)) → ⋃ j, C j = univ →
      (∀ j, Surface.IsOfType (C j) (g j) (n j) 0) → ∀ (j : Fin k) (s : S), s ∈ C j →
        eulerCharacteristic (connectedComponent s) = 2 - 2 * g j - n j :=
    fun hopen hdisj hcover htype j s hs => by
      rw [connectedComponent_eq_of_mem hopen hdisj hcover (fun i =>
        have := (htype i).connectedSpace
        isPreconnected_iff_preconnectedSpace.2 inferInstance) hs]
      exact (htype j).eulerCharacteristic_eq_of_compact.2
  constructor
  · refine fun h => ⟨⟨0, h⟩, fun s => ?_⟩
    obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hsum⟩ := h
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ s))
    rw [key hopen hdisj hcover htype j s hj]
    have h0 : Surface.chiMinusOfType (g j) (n j) = 0 :=
      Finset.sum_eq_zero_iff.1 hsum.symm j (Finset.mem_univ j)
    unfold Surface.chiMinusOfType at h0
    omega
  · rintro ⟨⟨c, k, C, g, n, hopen, hdisj, hcover, htype, -⟩, h⟩
    refine ⟨k, C, g, n, hopen, hdisj, hcover, htype, (Finset.sum_eq_zero fun j _ => ?_).symm⟩
    have := (htype j).connectedSpace
    obtain ⟨s⟩ : Nonempty (C j) := inferInstance
    have h0 := h s
    rw [key hopen hdisj hcover htype j s s.2] at h0
    unfold Surface.chiMinusOfType
    omega

end FurtherTheorems.DualSurface

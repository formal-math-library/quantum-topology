import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Manifold.BicollarSide

/-!
# Bicollars of closed sides and of open regions

A bicollar of a closed surface in a three-manifold bounds the closed side of its non-positive
levels, or the open region of its negative levels.  The interior and the closure pass from the one
to the other.

## Main results

* `Published3.Links.SideBicollar.isSideBicollar_iff`: the closed sides with a bicollar are the
  closures of the regions that it bounds.
* `Published3.Links.SideBicollar.isBicollarBounding_iff`: the regions bounded by a bicollar are the
  interiors of the closed sides with this bicollar.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published3.Links.SideBicollar

variable {S P : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {A V : Set P} {u : S × ℝ → P}

/-- A bicollar bounds the interior of a closed side, and the side is the closure of its interior. -/
theorem isBicollarBounding_interior (h : Bridge.IsSideBicollar A u) :
    Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) u (interior A) ∧ closure (interior A) = A := by
  have hneg : ∀ p t, t < 0 → u (p, t) ∈ interior A := fun p t ht =>
    mem_interior.2 ⟨u '' {z | z.2 < 0}, by
      rintro _ ⟨z, hz, rfl⟩
      exact (h.mem_iff z.1 z.2).2 (le_of_lt hz),
      h.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const), (p, t), ht, rfl⟩
  have hcl : closure (interior A) = A := by
    refine (closure_minimal interior_subset h.isClosed).antisymm fun x hx => ?_
    by_cases hxi : x ∈ interior A
    · exact subset_closure hxi
    · obtain ⟨p, rfl⟩ : x ∈ range fun p => u (p, 0) := h.frontier_eq ▸ ⟨subset_closure hx, hxi⟩
      have hc : Continuous fun t => u (p, t) :=
        h.isOpenEmbedding.continuous.comp (Continuous.prodMk_right p)
      exact mem_closure_of_tendsto (hc.continuousWithinAt (s := Iio 0))
        (eventually_nhdsWithin_of_forall (hneg p))
  refine ⟨⟨h.isLocalDiffeomorph, h.injective, isOpen_interior, ?_, fun p t => ⟨fun ht => ?_,
    hneg p t⟩⟩, hcl⟩
  · rw [frontier, hcl, interior_interior, ← h.isClosed.frontier_eq, h.frontier_eq]
    ext x
    simp
  · refine lt_of_le_of_ne ((h.mem_iff p t).1 (interior_subset ht)) ?_
    rintro rfl
    have hp : u (p, 0) ∈ frontier A := h.frontier_eq ▸ mem_range_self p
    exact hp.2 ht

/-- The closure of a region bounded by a bicollar is a closed side with this bicollar, and the
region is the interior of its closure. -/
theorem isSideBicollar_closure (h : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) u V) :
    Bridge.IsSideBicollar (closure V) u ∧ interior (closure V) = V := by
  obtain ⟨hu, hi, hV, hf, hm⟩ := h
  have hfr : frontier V = range fun p => u (p, 0) := by
    rw [hf]
    ext x
    simp
  have hmem : ∀ p t, u (p, t) ∈ closure V ↔ t ≤ 0 := fun p t => by
    rw [closure_eq_self_union_frontier, mem_union, hm, hfr, le_iff_lt_or_eq]
    refine or_congr_right ⟨?_, fun ht => ⟨p, by rw [ht]⟩⟩
    rintro ⟨q, hq⟩
    exact (congrArg Prod.snd (hi hq)).symm
  have hint : interior (closure V) = V := by
    refine subset_antisymm (fun x hx => by_contra fun hxV => ?_) hV.subset_interior_closure
    obtain ⟨p, rfl⟩ : x ∈ range fun p => u (p, 0) :=
      hfr ▸ ⟨interior_subset hx, fun h => hxV (interior_subset h)⟩
    have hc : Continuous fun t => u (p, t) :=
      hu.contMDiff.continuous.comp (Continuous.prodMk_right p)
    obtain ⟨t, ht, ht0⟩ := ((hc.continuousWithinAt (s := Ioi 0)).eventually
      (isOpen_interior.mem_nhds hx)).and self_mem_nhdsWithin |>.exists
    exact (hmem p t).1 (interior_subset ht) |>.not_gt ht0
  exact ⟨⟨isClosed_closure, hu, hi, hmem, by
    rw [frontier, closure_closure, hint, ← hfr, frontier, hV.interior_eq]⟩, hint⟩

/-- **Closed sides with a bicollar**: `u` is a bicollar of the closed set `A` exactly when it bounds
the interior of `A` and `A` is the closure of its interior. -/
theorem isSideBicollar_iff : Bridge.IsSideBicollar A u ↔
    Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) u (interior A) ∧ closure (interior A) = A :=
  ⟨isBicollarBounding_interior, fun h => h.2 ▸ (isSideBicollar_closure h.1).1⟩

/-- **Regions bounded by a bicollar**: `u` bounds the open region `V` exactly when it is a bicollar
of the closure of `V` and `V` is the interior of its closure. -/
theorem isBicollarBounding_iff : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) u V ↔
    Bridge.IsSideBicollar (closure V) u ∧ interior (closure V) = V :=
  ⟨isSideBicollar_closure, fun h => h.2 ▸ (isBicollarBounding_interior h.1).1⟩

end Published3.Links.SideBicollar

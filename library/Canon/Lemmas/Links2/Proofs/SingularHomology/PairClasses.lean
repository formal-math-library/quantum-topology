import Canon.Lemmas.Links2.Proofs.SingularHomology.NullModulo
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PairTransfer

/-!
# Relative cycles on a subset

For subsets `B` and `K` of a space `X` the proofs call a chain a relative cycle on `K` if its
boundary is the sum of a chain that misses `K` and of a chain in `B`, and null on `K` if it is a
boundary up to such a sum: these are official chains of the two subspaces.  The official relative
cycles and boundaries of the pair `(X, Kᶜ ∪ B)` allow all chains in the union `Kᶜ ∪ B`.  If one of
`Kᶜ` and `B` contains the other, for instance if `B` is empty or `K` is the whole space, the notions
agree.  If both are open they have the same classes, by subdivision.

## Main results

* `Published2.Links.SingularHomology.isRelCycle_iff_mem_sup`,
  `Published2.Links.SingularHomology.isRelNull_iff_mem_sup`: both notions in terms of the official
  chains of the two subspaces, for all subsets.
* `Published2.Links.SingularHomology.isRelCycle_iff`,
  `Published2.Links.SingularHomology.isRelNull_iff`: the notions agree if one of the subsets `Kᶜ`
  and `B` contains the other.
* `Published2.Links.SingularHomology.exists_isRelCycle`,
  `Published2.Links.SingularHomology.isRelNull_iff_of_isOpen`: the classes agree if both are open.
-/

open CategoryTheory Published2.SingularHomology Set

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B K : Set X} {n : ℕ}

/-- An official relative cycle in terms of combinations of simplices. -/
theorem overEquiv_mem_relativeCycles_iff {A : Set X} {c : Canon.TwistedChains X R (n + 1)} :
    overEquiv X R (n + 1) c ∈ relativeCycles R A (n + 1) ↔
      Canon.chainBoundary X R n c ∈ Canon.twistedWithin R A n := by
  rw [← overEquiv_mem_subspaceChains_iff, overEquiv_boundary]
  rfl

/-- The sums of a chain that misses `K` and a chain in `B` are those of the official chains of the
two subspaces. -/
theorem overEquiv_mem_sup_iff {c : Canon.TwistedChains X R n} :
    overEquiv X R n c ∈ subspaceChains R Kᶜ n ⊔ subspaceChains R B n ↔
      c ∈ Canon.awayChains R B K n := by
  have h (A : Set X) :
      subspaceChains R A n = (Canon.twistedWithin R A n).map (overEquiv X R n).toLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := (overEquiv X R n).surjective x
    rw [overEquiv_mem_subspaceChains_iff, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rw [h, h, ← Submodule.map_sup, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

/-- A chain is a relative cycle on `K` exactly if its boundary is the sum of an official chain of
the complement of `K` and one of `B`. -/
theorem isRelCycle_iff_mem_sup {c : Canon.TwistedChains X R (n + 1)} :
    Canon.IsRelCycle B K c ↔
      (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom
        (overEquiv X R (n + 1) c) ∈ subspaceChains R Kᶜ n ⊔ subspaceChains R B n := by
  rw [← overEquiv_boundary, overEquiv_mem_sup_iff]
  rfl

/-- A chain is null on `K` exactly if it is, officially, the sum of a boundary, of a chain of the
complement of `K` and of a chain of `B`. -/
theorem isRelNull_iff_mem_sup {c : Canon.TwistedChains X R n} :
    Canon.IsRelNull B K c ↔ overEquiv X R n c ∈
      LinearMap.range (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom ⊔
        (subspaceChains R Kᶜ n ⊔ subspaceChains R B n) := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨_, ⟨overEquiv X R (n + 1) w, rfl⟩, _, overEquiv_mem_sup_iff.2 hw, ?_⟩
    rw [map_sub, Canon.chainBoundary, overEquiv_boundary, add_sub_cancel]
  · rintro ⟨_, ⟨w, rfl⟩, a, ha, h⟩
    obtain ⟨w, rfl⟩ := (overEquiv X R (n + 1)).surjective w
    refine ⟨w, overEquiv_mem_sup_iff.1 ?_⟩
    rwa [map_sub, Canon.chainBoundary, overEquiv_boundary, ← h, add_sub_cancel_left]

/-- A chain that misses `K` up to a chain in `B` is a chain in the union. -/
theorem awayChains_le : Canon.awayChains R B K n ≤ Canon.twistedWithin R (Kᶜ ∪ B) n :=
  sup_le (Canon.twistedWithin_mono subset_union_left) (Canon.twistedWithin_mono subset_union_right)

/-- The chains in the union of two subsets of which one contains the other. -/
theorem awayChains_eq (h : B ⊆ Kᶜ ∨ Kᶜ ⊆ B) :
    Canon.awayChains R B K n = Canon.twistedWithin R (Kᶜ ∪ B) n := by
  refine le_antisymm awayChains_le ?_
  rcases h with h | h
  · rw [union_eq_self_of_subset_right h]
    exact le_sup_left
  · rw [union_eq_self_of_subset_left h]
    exact le_sup_right

/-- **Relative cycles.**  If one of `Kᶜ` and `B` contains the other, the relative cycles on `K` of
the proofs are the official relative cycles of `(X, Kᶜ ∪ B)`. -/
theorem isRelCycle_iff (h : B ⊆ Kᶜ ∨ Kᶜ ⊆ B) {c : Canon.TwistedChains X R (n + 1)} :
    Canon.IsRelCycle B K c ↔ overEquiv X R (n + 1) c ∈ relativeCycles R (Kᶜ ∪ B) (n + 1) := by
  rw [overEquiv_mem_relativeCycles_iff, ← awayChains_eq h]
  rfl

/-- **Relative boundaries.**  If one of `Kᶜ` and `B` contains the other, the chains that are null on
`K` in the proofs are the official relative boundaries of `(X, Kᶜ ∪ B)`. -/
theorem isRelNull_iff (h : B ⊆ Kᶜ ∨ Kᶜ ⊆ B) {c : Canon.TwistedChains X R n} :
    Canon.IsRelNull B K c ↔ overEquiv X R n c ∈ relativeBoundaries R (Kᶜ ∪ B) n := by
  rw [overEquiv_mem_relativeBoundaries_iff, ← awayChains_eq h]
  rfl

/-- Subdivision brings the chains in the union of two open subsets into the sum. -/
theorem exists_subdivide_mem (hK : IsClosed K) (hB : IsOpen B) {c : Canon.TwistedChains X R n}
    (hc : c ∈ Canon.twistedWithin R (Kᶜ ∪ B) n) :
    ∃ r, ((Canon.EdgeTwist.trivial X R).subdivide n ^ r) c ∈ Canon.awayChains R B K n := by
  rw [Canon.awayChains_eq_small]
  refine ((Canon.EdgeTwist.trivial X R).eventually_iterate_subdivide_mem_of_within ?_ ?_).exists
  · rintro (_ | _)
    · exact hB
    · exact hK.isOpen_compl
  · rwa [← union_eq_iUnion]

/-- **Classes on open subsets.**  If `K` is closed and `B` open, every official relative cycle of
`(X, Kᶜ ∪ B)` has the class of a relative cycle on `K` of the proofs. -/
theorem exists_isRelCycle (hK : IsClosed K) (hB : IsOpen B) {c : Canon.TwistedChains X R (n + 1)}
    (hc : overEquiv X R (n + 1) c ∈ relativeCycles R (Kᶜ ∪ B) (n + 1)) :
    ∃ c', Canon.IsRelCycle B K c' ∧
      overEquiv X R (n + 1) (c - c') ∈ relativeBoundaries R (Kᶜ ∪ B) (n + 1) := by
  rw [overEquiv_mem_relativeCycles_iff] at hc
  obtain ⟨r, hr⟩ := exists_subdivide_mem hK hB hc
  let θ := Canon.EdgeTwist.trivial X R
  refine ⟨(θ.subdivide (n + 1) ^ r) c, ?_, ?_⟩
  · rw [Canon.IsRelCycle, Canon.chainBoundary, Canon.EdgeTwist.boundary_iterate_subdivide]
    exact hr
  · rw [overEquiv_mem_relativeBoundaries_iff]
    refine ⟨θ.iterateHomotopy (n + 1) r c, ?_⟩
    rw [← θ.boundary_iterateHomotopy r c, add_sub_cancel_left]
    exact (Canon.subdivide_mem_within r hc).2

/-- If `K` is closed and `B` open, a relative cycle on `K` of the proofs is null on `K` exactly if
it is an official relative boundary of `(X, Kᶜ ∪ B)`.  So both notions give the same homology. -/
theorem isRelNull_iff_of_isOpen (hK : IsClosed K) (hB : IsOpen B)
    {c : Canon.TwistedChains X R (n + 1)} (hc : Canon.IsRelCycle B K c) :
    Canon.IsRelNull B K c ↔ overEquiv X R (n + 1) c ∈ relativeBoundaries R (Kᶜ ∪ B) (n + 1) := by
  let θ := Canon.EdgeTwist.trivial X R
  rw [overEquiv_mem_relativeBoundaries_iff]
  refine ⟨fun ⟨w, hw⟩ => ⟨w, awayChains_le hw⟩, fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨r, hr⟩ := exists_subdivide_mem hK hB hw
  set a := c - θ.boundary (n + 1) w with ha
  have hda : θ.boundary n a ∈ Canon.awayChains R B K n := by
    rw [ha, map_sub, Canon.EdgeTwist.boundary_boundary, sub_zero]
    exact hc
  refine ⟨w + θ.iterateHomotopy (n + 1) r a, ?_⟩
  have h : c - θ.boundary (n + 1) (w + θ.iterateHomotopy (n + 1) r a) =
      (θ.subdivide (n + 1) ^ r) a + θ.iterateHomotopy n r (θ.boundary n a) := by
    rw [map_add, ← sub_sub, ← ha, sub_eq_iff_eq_add, add_assoc,
      add_comm (θ.iterateHomotopy n r (θ.boundary n a)), θ.boundary_iterateHomotopy]
    abel
  exact h ▸ add_mem hr (Canon.iterateHomotopy_mem_awayChains r hda)

end Published2.Links.SingularHomology

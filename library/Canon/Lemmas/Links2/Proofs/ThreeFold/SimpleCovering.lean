/-
Simple threefold branched coverings in the proofs.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.FinishLocal
import Canon.Lemmas.Topology.BranchedCover.IndexOfBranching
import Canon.Published2.ThreeFold

/-!
# Simple threefold branched coverings

The proofs speak of simple threefold models, `BranchedCover.IsThreeFoldModel`, and of their pairs
of sheets over small open sets, `BranchedCover.SheetPair`.  The models are the official simple
threefold branched coverings, and the pairs of sheets are their official splittings.

## Main statements

* `Published2.Links.ThreeFold.isThreeFoldModel_iff`
* `Published2.Links.ThreeFold.isSplit_iff_exists_sheetPair`
-/

open Set TopologicalSpace

namespace Published2.Links.ThreeFold

open Published2.ThreeFold

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {K : Set X}

/-- **Simple threefold branched coverings.**  The simple threefold models of the proofs are the
official simple threefold branched coverings. -/
theorem isThreeFoldModel_iff [T2Space M] :
    BranchedCover.IsThreeFoldModel p K ↔ IsSimpleCovering p K := by
  refine ⟨fun h => ⟨fun {y} hy => ?_, fun {y} hy => ?_⟩, fun h =>
    ⟨?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩⟩
  · have h1 := h.isCoveringMapOn y hy
    have h2 := h.card_fiber y hy
    have := h1.1
    have : Finite (p ⁻¹' {y}) := Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
    exact h1.of_fiber_homeomorph ⟨Finite.equivFinOfCardEq h2, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩
  · obtain ⟨a, b, -, h1⟩ := h.exists_pair y hy
    exact ⟨a, b, h1⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : p x ∈ K
    · obtain ⟨a, b, h1, ha, hb⟩ := h.exists_pair hx
      have h2 : x ∈ p ⁻¹' {p x} := rfl
      rw [h1] at h2
      rcases h2 with rfl | rfl
      exacts [ha.hasIndexOfBranching.continuousAt, hb.hasIndexOfBranching.continuousAt]
    · exact (h.isEvenlyCovered hx).continuousAt
  · exact (h.isEvenlyCovered hy).to_isEvenlyCovered_preimage
  · rw [← Nat.card_congr (h.isEvenlyCovered hy).fiberHomeomorph.toEquiv, Nat.card_fin]
  · obtain ⟨a, b, h1, ha, hb⟩ := h.exists_pair hy
    refine ⟨a, b, ?_, h1, ha, hb⟩
    rintro rfl
    exact absurd (ha.unique hb) (by norm_num)

/-- **Splittings of simple threefold coverings.**  The official splittings over an open set are the
pairs of sheets of the proofs for which the map is continuous on the plain sheet, as it is for every
continuous map. -/
theorem isSplit_iff_exists_sheetPair {U : Opens X} {A B : Opens M} :
    IsSplit p K U A B ↔
      ContinuousOn p B ∧ ∃ s : BranchedCover.SheetPair p K U, s.fold = A ∧ s.flat = B := by
  constructor
  · intro h
    refine ⟨continuousOn_iff_continuous_domRestrict.2
      (continuous_subtype_val.comp h.single.continuous), ⟨A, B, U.isOpen, A.isOpen, B.isOpen,
        h.disjoint, h.union_eq, ⟨fun x hx => h.union_eq.subset (Or.inr hx), fun x hx y hy hxy => ?_,
        fun u hu => ?_⟩, fun O hO hO' => ?_, fun _ => h.double⟩, rfl, rfl⟩
    · exact congrArg Subtype.val (h.single.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
        (Subtype.ext hxy))
    · obtain ⟨x, hx⟩ := h.single.surjective ⟨u, hu⟩
      exact ⟨x, x.2, congrArg Subtype.val hx⟩
    · have h1 := U.isOpen.isOpenMap_subtype_val _
        (h.single.isOpenMap _ (hO'.preimage continuous_subtype_val))
      convert h1 using 1
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨⟨x, hO hx⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
  · rintro ⟨hc, s, hA, hB⟩
    have h1 : (A : Set M) ∪ B = p ⁻¹' U := hA ▸ hB ▸ s.union_eq
    have h2 : BijOn p B U := hB ▸ s.bijOn_flat
    refine ⟨hA ▸ hB ▸ s.disjoint, h1, ?_, ?_, ?_, ?_⟩
    · have h3 := s.isDoubleBranchedCover
      rw [hA] at h3
      exact h3 _
    · exact hc.mapsToRestrict _
    · intro O hO
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have h3 := s.isOpenMap_flat (O' ∩ B) (hB ▸ inter_subset_right) (hO'.inter B.isOpen)
      convert h3.preimage continuous_subtype_val using 1
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, x.2⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, h4⟩
        exact ⟨⟨x, hx'⟩, hx, Subtype.ext h4⟩
    · exact h2.bijective

end Published2.Links.ThreeFold

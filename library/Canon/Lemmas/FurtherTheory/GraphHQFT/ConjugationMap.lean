/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation
import Canon.Lemmas.EilenbergMacLane.PointedMaps

/-!
# The self-maps of an aspherical manifold that conjugate its fundamental group

## Main results

* `FurtherTheory.GraphHQFT.exists_conjugationMap_eq`
-/

namespace FurtherTheory.GraphHQFT

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- If `X` is a `K(G, 1)`, here a closed manifold, then `conjugationMap` is a self-map that acts on
`G` by `α ↦ κ⁻¹ α κ`, and this map is unique up to homotopy. -/
theorem exists_conjugationMap_eq [T2Space X] [CompactSpace X] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (hX : IsEilenbergMacLaneOneB G X) (κ : G) :
    ∃ h : InnerMap φ κ⁻¹, conjugationMap φ κ = ⟨κ⁻¹, h⟩ ∧
      ∀ h' : InnerMap φ κ⁻¹, h'.1.1.HomotopicRel h.1.1 {x} := by
  obtain ⟨a, rfl⟩ := φ.surjective κ
  obtain ⟨h, hx, H, H'⟩ := hX.exists_map_eq_conj (n := n) a
  have hu : ∃ b : InnerMap φ (φ a)⁻¹, ∀ b' : InnerMap φ (φ a)⁻¹, b'.1.1.HomotopicRel b.1.1 {x} :=
    ⟨⟨⟨h, by rintro _ rfl; exact hx⟩, fun α => by simp [H α]⟩,
      fun b' => H' b'.1.1 (b'.1.2 x rfl) fun α => φ.injective (by simp [b'.2 α])⟩
  exact ⟨_, dif_pos hu, hu.choose_spec⟩

end FurtherTheory.GraphHQFT

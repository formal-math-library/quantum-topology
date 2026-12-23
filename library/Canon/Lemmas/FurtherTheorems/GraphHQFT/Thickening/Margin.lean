/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart

/-!
# Neighbourhoods of several thick boxes

Disjoint compact parts of thick boxes have disjoint neighbourhoods of the same width.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.eventually_room`: neighbourhoods of parts of thick boxes.
-/

open Set Filter Function Topology
open FieldTheoryResults.SurgeryHQFT (box)
open FurtherTheory.GraphHQFT (IsThick within)

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- A compact set that is moved a little stays in its neighbourhood. -/
theorem eventually_forall_mem {Y : Type*} [TopologicalSpace Y] {A N : Set Y} (hA : IsCompact A)
    (hN : IsOpen N) (hAN : A ⊆ N) {D : ℝ → Y → Y} (hD : Continuous fun p : ℝ × Y => D p.1 p.2)
    (hD₀ : ∀ p, D 0 p = p) : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ p ∈ A, D σ p ∈ N :=
  hA.eventually_forall_of_forall_eventually fun p hp =>
    (hD.tendsto (0, p)).eventually (hN.mem_nhds (by simpa [hD₀ p] using hAN hp))

variable {W : HQFT.Cobordism.{0} 2}

/-- **Disjoint parts of thick boxes have disjoint neighbourhoods** of the same width in given open
sets. -/
theorem eventually_room {ι : Type*} [Finite ι] {F : ι → Set Bool} {f : ι → ℝ × ℝ × ℝ → W.W}
    (C : ∀ j, ThickChart (F j) (f j)) {A : ι → Set (ℝ × ℝ × ℝ)} (hA : ∀ j, IsCompact (A j))
    (hAb : ∀ j, A j ⊆ box) {D : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : Continuous fun p : ℝ × ℝ × ℝ × ℝ => D p.1 p.2) (hD₀ : ∀ p, D 0 p = p)
    (hDF : ∀ j σ, ∀ p ∈ A j, D σ p ∈ within (F j)) {Z : ι → Set W.W} (hZ : ∀ j, IsOpen (Z j))
    (h : ∀ j, f j '' A j ⊆ Z j) (hd : ∀ i j, i ≠ j → Disjoint (f i '' A i) (f j '' A j)) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), (∀ j, ∀ p ∈ A j, D σ p ∈ (C j).dom ∧ f j (D σ p) ∈ Z j) ∧
      ∀ i j, i ≠ j → ∀ p ∈ A i, ∀ q ∈ A j, f i (D σ p) ≠ f j (D σ q) := by
  have hsub : ∀ j, A j ⊆ (C j).dom ∩ within (F j) := fun j p hp =>
    ⟨(C j).box_subset (hAb j hp), box_subset_within _ (hAb j hp)⟩
  -- the boxes stay in open sets
  have key : ∀ j (V : Set W.W), IsOpen V → f j '' A j ⊆ V →
      ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ p ∈ A j, D σ p ∈ (C j).dom ∧ f j (D σ p) ∈ V := fun j V hV hAV => by
    obtain ⟨N, hN, hNV⟩ := continuousOn_iff'.1 (C j).continuousOn V hV
    refine (eventually_forall_mem (hA j) (hN.inter (C j).isOpen_dom)
      (fun p hp => ⟨?_, (hsub j hp).1⟩) hD hD₀).mono fun σ hσ p hp => ⟨(hσ p hp).2, ?_⟩
    · exact (hNV.subset ⟨hAV (mem_image_of_mem _ hp), hsub j hp⟩).1
    · exact (hNV.superset ⟨(hσ p hp).1, (hσ p hp).2, hDF j σ p hp⟩).1
  refine (eventually_all.2 fun j => key j _ (hZ j) (h j)).and
    (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
  by_cases hij : i = j
  · exact Eventually.of_forall fun σ hne => absurd hij hne
  have hc : ∀ j, IsCompact (f j '' A j) := fun j =>
    (hA j).image_of_continuousOn ((C j).continuousOn.mono (hsub j))
  obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hc i) (hc j)
    (hd i j hij)
  filter_upwards [key i U hU hiU, key j V hV hjV] with σ h₁ h₂ _ p hp q hq
  exact hUV.ne_of_mem (h₁ p hp).2 (h₂ q hq).2

end FurtherTheorems.GraphHQFT.Thickening

end

/-
A second associativity move leads back.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionInverse
import Canon.Lemmas.FurtherNotions.SeamMovesTests.OuterCircle

/-!
# A second associativity move

In a sphere with four holes which is marked by stars a second associativity move leads back to the
first marking, with its distinguished edges.  This is the relation `A² = id`.

## Main result

* `FurtherNotions.SeamMoves.exists_second_move`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass
open BordismPresentation.Markings (mem_homeoGroup_of_isotopic mem_open_of_apply_mem mem_region
  subset_region)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X} {φ : ℂ → S}

/-- The only cut of a sphere with four holes is drawn as in an A-move. -/
theorem isDrawnBelow_of_hasCutAt (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1) {b : ℝ}
    (hb : b = -1 ∨ b = 1) (h : HasCutAt M φ b) :
    IsDrawnBelow M 4 {-2, 0, 2} {sphere (b : ℂ) 2} {s | b - 2 * Complex.I ∈ s} φ := by
  obtain ⟨L, hL⟩ := exists_isDrawnCut_of_hasCutAt hS hM hb h
  obtain ⟨-, -, -, -, hint, hφb⟩ := hL.covers hS hM
  have hφ := hL.isLowerChart.isPieceChart
  have hp : (b - (2 : ℝ) * Complex.I : ℂ) ∈ holedDisc 4 {-2, 0, 2} :=
    BordismPresentation.openHoledDisc_subset _ _ (hL.isRoundCut.subset (by simp))
  refine hL.isRoundCut.isDrawnBelow (by norm_num) (isCutSystem L) hφ hL.curves
    (hL.points ▸ subset_insert _ _) fun A hA => ?_
  obtain ⟨s, hs, hsc, rfl⟩ := hL.edges A hA
  refine ⟨s, hs, hsc, rfl, fun hAd => ?_, fun hps => ?_⟩
  · obtain ⟨z, hz, e⟩ := h.2.2.2.2 _ ⟨hAd, hA.2⟩
    exact hφb.injOn (hs hz).1 (by simpa using hp) e ▸ hz
  · -- in its pair of pants only one edge ends at the cut, so it is the distinguished one
    obtain ⟨V, hV, hAV⟩ := exists_piece_of_mem_edges M hA.1
    have hVU : V ⊆ φ '' openHoledDisc 4 {-2, 0, 2} := fun x hx => by
      rw [hint, ← ModelWithCorners.compl_boundary]
      exact (mem_region.1 (subset_region hV hx)).1
    obtain ⟨B, B', hB, rfl⟩ : ∃ B B', IsSides b 2 B B' ∧
        V = φ '' (openHoledDisc 4 {-2, 0, 2} \ B') := by
      rcases hL.eq_side_or (.inl ⟨rfl, rfl⟩) hV hVU with e | e
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, e⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, e⟩]
    obtain ⟨D, hD⟩ := hL.exists_distinguished hB
    have hD' := hD.superset rfl
    obtain ⟨R₁, a₁, σ, hσ, hσ₀, hψ⟩ := hL.exists_isCutMap hB
    obtain ⟨A₀, hA₀, hr⟩ := hψ.exists_isRoot
    have hσU : φ ∘ σ '' openHoledDisc R₁ a₁ = φ '' (openHoledDisc 4 {-2, 0, 2} \ B') := by
      rw [image_comp, hσ.bijOn_open.image_eq]
    have key := fun A' hA' hp => hL.eq_of_mem (A' := A') hσ hσ₀ hψ hA₀ hr (hσU ▸ hA')
      (by simpa using hp)
    rw [key _ hAV (mem_image_of_mem φ hps), ← key D ⟨M.distinguished_subset hD'.1, hD'.2⟩
      (h.2.2.2.2 D ⟨hD'.1, hD'.2.mono (inter_subset_inter_right _ hVU)⟩)]
    exact hD'.1

/-- **A second associativity move leads back** to the first marking, with its distinguished edges.
This is the relation `A² = id`. -/
theorem exists_second_move [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1)
    (h : IsAssociativityMove M M') : ∃ N : Marking X, IsAssociativityMove M' N ∧ M ≈ N := by
  obtain ⟨φ, hφ, hφ', ho⟩ := h
  have hM' := ncard_curves_eq_one hM hφ hφ' ho
  have hA : IsAMove M M' := ⟨φ, ho,
    by simpa using isDrawnBelow_of_hasCutAt hS hM (.inl rfl) (by simpa using hφ),
    by simpa using isDrawnBelow_of_hasCutAt hS hM' (.inr rfl) (by simpa using hφ')⟩
  obtain ⟨K, K', hK, hK', hA⟩ := hA.exists_equiv hS hM
  obtain ⟨k, hk, hkK⟩ := Setoid.symm hK
  let k' : homeoGroup X.orientation (∅ : Set S) :=
    ⟨k, mem_homeoGroup_of_isotopic (Homeomorph.mem_isotopicToOne.1 hk)⟩
  obtain ⟨ψ, ho', h₁, h₂⟩ := eq_image k' hkK ▸ isAMove_image k' hA
  have h₁ : HasCutAt M' ψ (-1 : ℝ) := cut_of_isDrawnBelow (.inl rfl) (by simpa using h₁)
  have h₂ : HasCutAt _ ψ (1 : ℝ) := cut_of_isDrawnBelow (.inr rfl) (by simpa using h₂)
  exact ⟨image k' K', ⟨ψ, by simpa using h₁, by simpa using h₂, ho'⟩,
    Setoid.trans hK' ⟨k, hk, isImage_image k' K'⟩⟩

end FurtherNotions.SeamMoves

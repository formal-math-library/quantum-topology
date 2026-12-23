/-
Closed leaves and minimality of a half-translation structure, on a covering surface.
-/
import Canon.Lemmas.Links2.HalfTranslation.Descent
import Canon.Published2.HalfTranslation.Leaf

/-!
# Leaves below a covering

## Main results

* `Published2.Links.HalfTranslation.Descends.exists_isClosedLeaf_iff`: closed leaves.
* `Published2.Links.HalfTranslation.Descends.isMinimal_iff`,
  `Published2.Links.HalfTranslation.Descends.isUniformlyMinimal_iff`: minimality.
-/

open Set
open Published2.HalfTranslation

namespace Published2.Links.HalfTranslation.Descends

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {F : FlatStructure X} {π : X → S}

/-- The closed leaves of `S`, on a covering. -/
theorem exists_isClosedLeaf_iff [T2Space S] (h : Descends F π) (hπ : IsCoveringMap π) :
    (∃ γ, h.flatStructure.IsClosedLeaf γ) ↔
      ∃ γ, F.IsHorizontal univ γ ∧ ∃ T > 0, Function.Periodic (π ∘ γ) T := by
  simp only [FlatStructure.IsClosedLeaf, isHorizontal_iff]
  constructor
  · rintro ⟨γ, hγ, T, hT, hper⟩
    obtain ⟨δ, hδ, hδγ⟩ := h.exists_isStraight hπ continuous_id mem_univ (fun _ _ => rfl) hγ
    rw [eqOn_univ] at hδγ
    exact ⟨δ, hδ, T, hT, hδγ ▸ hper⟩
  · rintro ⟨γ, hγ, T, hT, hper⟩
    exact ⟨_, h.isStraight_comp hγ, T, hT, hper⟩

/-- Minimality, on a covering. -/
theorem isMinimal_iff [T2Space S] (h : Descends F π) (hπ : IsCoveringMap π) :
    h.flatStructure.IsMinimal ↔
      ∀ γ, F.IsHorizontal (Ici 0) γ → Dense ((π ∘ γ) '' Ici 0) := by
  simp only [FlatStructure.IsMinimal, isHorizontal_iff]
  refine ⟨fun H γ hγ => H _ (h.isStraight_comp hγ), fun H γ hγ => ?_⟩
  obtain ⟨δ, hδ, hδγ⟩ := h.exists_isStraight hπ (ρ := fun t => max 0 t) (by fun_prop)
    (fun t => le_max_left _ _) (fun t ht => max_eq_right ht) hγ
  exact hδγ.image_eq ▸ H δ hδ

/-- Uniform minimality, on a covering. -/
theorem isUniformlyMinimal_iff [T2Space S] (h : Descends F π) (hπ : IsCoveringMap π) :
    h.flatStructure.IsUniformlyMinimal ↔ ∀ ε > 0, ∃ L, ∀ γ δ : ℝ → X, F.IsHorizontal (Icc 0 L) γ →
      F.IsVertical (Icc 0 ε) δ → ∃ s ∈ Icc 0 L, ∃ t ∈ Icc 0 ε, π (γ s) = π (δ t) := by
  simp only [FlatStructure.IsUniformlyMinimal, isHorizontal_iff, isVertical_iff]
  refine ⟨fun H ε hε => (H ε hε).imp fun L hL γ δ hγ hδ =>
    hL _ _ (h.isStraight_comp hγ) (h.isStraight_comp hδ), fun H ε hε => ?_⟩
  have key {b : ℝ} (hb : 0 ≤ b) {u : Circle} {γ : ℝ → S}
      (hγ : h.flatStructure.IsStraight u (Icc 0 b) γ) :
      ∃ δ : ℝ → X, F.IsStraight u (Icc 0 b) δ ∧ EqOn (π ∘ δ) γ (Icc 0 b) :=
    h.exists_isStraight hπ (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc 0 b hb t).2) (fun t ht => congrArg _ (projIcc_of_mem hb ht)) hγ
  obtain ⟨L, hL⟩ := H ε hε
  refine ⟨max 0 L, fun γ δ hγ hδ => ?_⟩
  obtain ⟨γ', hγ', e⟩ := key (le_max_left 0 L) hγ
  obtain ⟨δ', hδ', e'⟩ := key hε.le hδ
  have hsub : Icc 0 L ⊆ Icc 0 (max 0 L) := Icc_subset_Icc_right (le_max_right 0 L)
  obtain ⟨s, hs, t, ht, hst⟩ := hL γ' δ' (isStraight_mono hγ' hsub) hδ'
  exact ⟨s, hsub hs, t, ht, ((e (hsub hs)).symm.trans hst).trans (e' ht)⟩

end Published2.Links.HalfTranslation.Descends

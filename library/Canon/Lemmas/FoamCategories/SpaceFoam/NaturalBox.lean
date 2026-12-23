/-
Local moves of foams in natural position.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.SmallMotions
import Canon.Lemmas.FoamCategories.SpaceFoam.TurnBox

/-!
# Local moves of foams in natural position

Two foams that differ by a local move are seen through one motion of the plane such that both are in
natural position and the move takes place in an upright box.

## Main results

* `FoamCat.SpaceFoam.IsLocalMove.exists_isNatural`: this motion.
-/

open Set

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F F' : SpaceFoam ι}

/-- **Local moves of foams in natural position**, in an upright box. -/
theorem IsLocalMove.exists_isNatural [Finite ι] (h : IsLocalMove κ F F')
    (hF : F.IsLeftDirected κ N) (hF' : F'.IsLeftDirected κ N) (hG : F.IsGeneric)
    (hG' : F'.IsGeneric) : ∃ (φ : ℂ ≃ₜ ℂ) (A : Finset ℕ) (p : ℂ) (a b : ℝ) (K : Set ℂ),
      IsPlaneMotion φ ∧ (F.comp φ).IsNatural ∧ (F'.comp φ).IsNatural ∧ 0 < a ∧ 0 < b ∧
      (∀ z ∈ box p 1 a b, |z.re| < 1 ∧ |z.im| < 1) ∧ IsBraidedOn κ (F.comp φ) A p 1 a b ∧
      IsBraidedOn κ (F'.comp φ) A p 1 a b ∧ IsCompact K ∧ K ⊆ interior (box p 1 a b) ∧
      (∀ k, ∀ z ∉ K, (F'.comp φ).gap k z = (F.comp φ).gap k z) ∧
      ∀ i, (F'.comp φ).dot i = (F.comp φ).dot i ∨
        (F.comp φ).dot i ∈ K ∧ (F'.comp φ).dot i ∈ K := by
  obtain ⟨φ, A, p, a, b, K, hφ, ha, hb, hbox, hA, hA', hK, hKbox, hgap, hdot⟩ :=
    h.exists_upright hF.smooth hF'.smooth
  have hF₁ := hF.comp hφ
  have hF₁' := hF'.comp hφ
  obtain ⟨η₁, hη₁, h₁⟩ := hA.exists_forall hF₁ one_ne_zero ha hb
  obtain ⟨η₂, hη₂, h₂⟩ := hA'.exists_forall hF₁' one_ne_zero ha hb
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_thickening_subset_open isOpen_interior hKbox
  obtain ⟨ψ, hψ, hd, hn, hn', hN, hN'⟩ := SpaceFoam.exists_isNatural hF₁ hF₁' (hG.comp hF hφ)
    (hG'.comp hF' hφ) (lt_min hδ (lt_min hη₁ hη₂))
  have hle := min_le_right δ (min η₁ η₂)
  refine ⟨ψ.trans φ, A, p, a, b, ψ ⁻¹' K, hψ.trans hφ, hN, hN', ha, hb, hbox,
    h₁ _ (hF₁.comp hψ).outer (hn.mono (hle.trans (min_le_left _ _))),
    h₂ _ (hF₁'.comp hψ).outer (hn'.mono (hle.trans (min_le_right _ _))), ψ.isCompact_preimage.2 hK,
    fun z hz => hKδ (Metric.mem_thickening_iff.2 ⟨ψ z, hz, ?_⟩), fun k z hz => hgap k (ψ z) hz,
    fun i => (hdot i).imp (congrArg ψ.symm) fun h => ?_⟩
  · rw [dist_comm]
    exact (hd z).trans_le (min_le_left _ _)
  · simpa [comp] using h

end FoamCat.SpaceFoam

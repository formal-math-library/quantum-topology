/-
Stars of framed problems are framed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarFraming

/-!
# Framed stars

A star over a cap is framed when its centre and its pieces are, with bounds that do not see the
scales.

## Main results

* `KnotContact.DiscProblem.exists_isFramed_of_isStar`

Role: lemma.
-/

open Set

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator} {n : ℕ}
  {Q : Fin n → (ℂ → Vec) → ℝ} {X : Finset ℂ}

/-- **Stars are framed.** -/
theorem exists_isFramed_of_isStar (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ Λ η : ℝ, 0 < η ∧
      ∀ (Z : Fin P.arity → EndProblem) (y lam ρ : Fin P.arity → ℝ) (R : EndProblem)
        (eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns)
        (eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations),
        (∀ i, (Z i).IsOver (C i) ∧ (Z i).IsPiece N A M δ) → R.IsOver top →
        (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        P.IsStar X Q Z y lam ρ Λ η R eU eQ → R.IsFramed P.radial := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isPiece_of_isStar hP hends hQ hX
  obtain ⟨δ₂, hδ₂, h₂⟩ := htop.exists_isFramed_iff
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ N A M => ?_⟩
  obtain ⟨Λ, η, N', A', M', hη, h⟩ := h₁ δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ N A M
  refine ⟨Λ, η, hη, fun Z y lam ρ R eU eQ hZ hR himage hs => ?_⟩
  refine (h₂ δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ R hR himage
    (hs.exists_image_far hends fun i => ?_) (hs.form_mem hQ.2.1 fun i k => ?_)).2
      ⟨N', A', M', h Z y lam ρ R eU eQ hZ hR himage hs⟩
  · obtain ⟨-, -, X, f, a, b, -, -, -, -, h5, -⟩ := (hZ i).2
    exact ⟨A, h5⟩
  · obtain ⟨-, -, X, f, a, b, -, -, -, -, -, h6, h7, -⟩ := (hZ i).2
    have h8 : (Z i).form k = ∑ z ∈ (f k).support, fun ξ : ℂ → Vec => f k z (ξ z) := by
      funext ξ
      rw [h7, Finsupp.sum, Finset.sum_apply]
    rw [h8]
    exact Submodule.sum_mem _ fun z hz => Submodule.subset_span
      ⟨z, ⟨(h6 k z hz).1, fun j => j.elim0⟩, f k z, rfl⟩

end KnotContact.DiscProblem

end

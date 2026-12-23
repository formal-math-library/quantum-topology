/-
Embeddings of a bordism whose height, or all of whose coordinates, are a product near the ends.
-/
import Canon.Lemmas.Bordism.CollaredEmbedding
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Published3.Bordism.CollaredEmbedding

/-!
# Collared embeddings of a two-dimensional bordism

`BordismB.IsCollaredEmbedding` asks of an embedding of a two-dimensional bordism in `E × ℝ` that
its height grows with speed one along the collars of the ends.  A collared embedding of the
cobordism category is a product there, that is, its other coordinates are constant along the
collars.

## Main results

* `Published3.Links.isCollaredEmbedding_iff`
-/

open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : BordismB.ClosedOrientedManifold 1} {W : BordismB M N} {a b : ℝ} {j : W.carrier → E × ℝ}

/-- **The collared embeddings of a two-dimensional bordism** are the embeddings with collared height
whose coordinates in `E` do not change along the collars near the ends. -/
theorem isCollaredEmbedding_iff :
    IsCollaredEmbedding W a b j ↔ BordismB.IsCollaredEmbedding W j a b ∧
      (∃ j₀ : M.carrier → E, ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (x : M.carrier),
        t.1 0 < ε → (j (W.inCollar (t, x))).1 = j₀ x) ∧
      ∃ j₁ : N.carrier → E, ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (y : N.carrier),
        t.1 0 < ε → (j (W.outCollar (t, y))).1 = j₁ y := by
  constructor
  · intro h
    obtain ⟨j₀, ε₀, h₀, e₀⟩ := h.inCollar
    obtain ⟨j₁, ε₁, h₁, e₁⟩ := h.outCollar
    refine ⟨⟨h.isSmoothEmbedding.contMDiff, h.isSmoothEmbedding.isEmbedding.injective, fun x => ?_,
      h.lt, ⟨ε₀, h₀, fun p hp => by rw [e₀ p.1 p.2 hp]⟩,
      ⟨ε₁, h₁, fun p hp => by rw [e₁ p.1 p.2 hp]⟩, fun x hx => h.mem_Ioo x ?_⟩,
      ⟨j₀, ε₀, h₀, fun t x ht => by rw [e₀ t x ht]⟩, ⟨j₁, ε₁, h₁, fun t y ht => by rw [e₁ t y ht]⟩⟩
    · exact (h.isSmoothEmbedding.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
    · exact (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  · rintro ⟨h, ⟨j₀, δ₀, k₀, f₀⟩, j₁, δ₁, k₁, f₁⟩
    obtain ⟨ε₀, h₀, e₀⟩ := h.inCollar
    obtain ⟨ε₁, h₁, e₁⟩ := h.outCollar
    refine ⟨h.lt, ?_, fun w hw => h.mem_Ioo w ?_,
      ⟨j₀, min ε₀ δ₀, lt_min h₀ k₀, fun t x ht => Prod.ext (f₀ t x (ht.trans_le (min_le_right _ _)))
        (e₀ (t, x) (ht.trans_le (min_le_left _ _)))⟩,
      ⟨j₁, min ε₁ δ₁, lt_min h₁ k₁, fun t y ht => Prod.ext (f₁ t y (ht.trans_le (min_le_right _ _)))
        (e₁ (t, y) (ht.trans_le (min_le_left _ _)))⟩⟩
    · rcases isEmpty_or_nonempty W.carrier with hW | ⟨⟨x⟩⟩
      · exact ⟨⟨E × ℝ, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
          (h.contMDiff.continuous.isClosedEmbedding h.injective).isEmbedding⟩
      · refine Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv ?_ h.contMDiff h.injective
          h.injective_mfderiv
        let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E × ℝ :=
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E × ℝ) j x).toLinearMap
        simpa using f.finrank_le_finrank_of_injective (h.injective_mfderiv x)
    · exact fun hb => Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hw hb

end Published3.Links

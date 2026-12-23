/-
Gluing tangles with collared bands along a surface.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFraming

/-!
# Gluing tangles with collared bands

Two bordisms meet along a surface with banded points and carry tangles whose bands run along the
collars of that surface.  In the glued bordism the bands join to closed bands, whose middle lines
are those of the two tangles.

## Main results

* `Skein.RunsAlong.core_eq`: bands which run along others have the same middle lines.
* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.isRelFramingOf_union`: the glued tangle and its
  middle lines.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT

noncomputable section

/-- Bands which run along others have the same middle lines. -/
theorem Skein.RunsAlong.core_eq {ι ι' W : Type*} {dc : ι → Set ℝ} {c : ι → ℝ × ℝ → W}
    {dr : ι' → Set ℝ} {r : ι' → ℝ × ℝ → W} (h : RunsAlong dc c dr r) :
    {x | ∃ i, ∃ s ∈ dc i, c i (s, 0) = x} = {x | ∃ i, ∃ s ∈ dr i, r i (s, 0) = x} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, s, hs, rfl⟩
    obtain ⟨y, σ, v, g, -, -, hev⟩ := h.1 i s hs
    obtain ⟨h1, h2⟩ := hev.self_of_nhds hs
    rw [sub_self, mul_zero, add_zero] at h1 h2
    rw [mul_zero] at h2
    exact ⟨y, σ, h1, h2.symm⟩
  · rintro _ ⟨y, σ, hσ, rfl⟩
    exact h.2 y σ hσ

/-- A rectangle run through lengthwise in the other direction, read from one of its ends. -/
theorem Skein.endGerm_reverse {W : Type*} (a : ℝ × ℝ → W) (e : Bool) (s t : ℝ) :
    endGerm (fun q => a (1 - q.1, q.2)) e (s, t) = endGerm a (!e) (s, -t) := by
  cases e <;> simp [endGerm]

/-- An empty family of framed points before the others may be left out. -/
theorem Skein.isRelLinkParam_append_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k l n m : ℕ} (hk : k = 0)
    (F : Fin k → ℝ → W) (η : Fin l → ℝ → W) {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} :
    IsRelLinkParam I N (Fin.append F η) b a ↔ IsRelLinkParam I N η b a := by
  subst hk
  have key : ∀ {k : ℕ} (e : k = l),
      IsRelLinkParam I N (η ∘ Fin.cast e) b a ↔ IsRelLinkParam I N η b a := by
    rintro _ rfl
    rfl
  rw [Subsingleton.elim F Fin.elim0, Fin.elim0_append, key]

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S} {M N : ClosedOrientedManifold 2}
  {W₁ : BordismB M S.surface} {W₂ : BordismB S.surface N} {X : BordismB M N}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} {T₁ K₁ : Set W₁.carrier}
  {T₂ K₂ : Set W₂.carrier}

/-- **Glued bands.**  Let two tangles with collared bands end at the same banded points of the
surface along which their bordisms are glued.  Then their union is a framed link, and the middle
lines of its bands are those of the two tangles. -/
theorem IsCollaredFraming.isRelFramingOf_union (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₁ : IsCollaredFraming P W₁.outCollar T₁ K₁) (h₂ : IsCollaredFraming P W₂.inCollar T₂ K₂)
    {k : ℕ} (hk : k = 0) (ξ : Fin k → ℝ → X.carrier) :
    Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ ξ (j₁ '' T₁ ∪ j₂ '' T₂) (j₁ '' K₁ ∪ j₂ '' K₂) := by
  subst hk
  obtain ⟨ε₁, hε₁, hs₁⟩ := h₁.exists_straight W₁.isCollarMap_outCollar
  obtain ⟨ε₂, hε₂, hs₂⟩ := h₂.exists_straight W₂.isCollarMap_inCollar
  obtain ⟨n₁, m₁, b₁, a₁, δ₁, hp₁, rfl, hK₁, hδ₁, hg₁⟩ :=
    h₁.exists_param W₁.injective_outCollar one_pos
  obtain ⟨n₂, m₂, b₂, a₂, δ₂, hp₂, rfl, hK₂, hδ₂, hg₂⟩ :=
    h₂.exists_param W₂.injective_inCollar one_pos
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨n, m, b, a, hp, hset, hrun, -⟩ := h.exists_relLinkParam_union (η := P.cable)
    P.contMDiffOn_cable (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht')
    (F₁ := Fin.elim0) (fun i => i.elim0) (F₂ := Fin.elim0) (fun i => i.elim0)
    ((isRelLinkParam_append_iff rfl _ _).2 hp₁) ((isRelLinkParam_append_iff rfl _ _).2 hp₂.comp_neg)
    one_pos
    (δ₁ := min (min δ₁ ε₁) (1 / 4)) (lt_min (lt_min hδ₁ hε₁) (by norm_num)) (min_le_right _ _)
    (fun j e i he s hs => hg₁ j e i he s
      ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
    (δ₂ := min δ₂ ε₂) (lt_min hδ₂ hε₂)
    (fun j e i he s hs t ht => by
      rw [endGerm_reverse, hg₂ j (!e) i (fun t ht => ?_) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ _
        (hneg t ht)]
      · rfl
      · have := he (-t) (hneg t ht)
        rwa [endGerm_reverse, neg_neg] at this)
  have hp' : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a := Subsingleton.elim _ ξ ▸ hp
  rw [arcSet_reverse] at hset
  refine ⟨⟨n, m, b, a, hp', hset.symm⟩, n, m, b, a, hp', hset.symm, ?_⟩
  have hseam : ∀ i, ∀ σ ∈ Ioo (-min (min (min δ₁ ε₁) (1 / 4)) (min δ₂ ε₂))
      (min (min (min δ₁ ε₁) (1 / 4)) (min δ₂ ε₂)),
      seamStrip (bicollar W₁ W₂ j₁ j₂) (P.cable i) 1 (σ, 0) ∈ j₁ '' K₁ ∪ j₂ '' K₂ := by
    intro i σ hσ
    rw [seamStrip, one_mul]
    rcases le_total σ 0 with h0 | h0
    · rw [IsGluing.bicollar_of_nonpos h0]
      refine Or.inl ⟨_, (hs₁ _ ?_).2.2 ⟨i, rfl⟩, rfl⟩
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0), neg_lt]
      exact (neg_le_neg ((min_le_left _ _).trans ((min_le_left _ _).trans
        (min_le_right _ _)))).trans_lt hσ.1
    · rw [h.bicollar_of_nonneg h0]
      refine Or.inr ⟨_, (hs₂ _ ?_).2.2 ⟨i, rfl⟩, rfl⟩
      rw [halfLineCoord_mk_of_nonneg h0]
      exact hσ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  ext x
  have hx := Set.ext_iff.1 hrun.core_eq x
  simp only [mem_ofPred_eq, Sum.exists, KRel.coreDom, Sum.elim_inl, Sum.elim_inr, mem_univ,
    true_and, mem_Icc, and_assoc] at hx
  refine Iff.trans ⟨?_, ?_⟩ hx.symm
  · rw [hK₁, hK₂]
    rintro (⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, s, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, s, hs.1, hs.2, rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨i, s, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨j, 1 - s, sub_nonneg.2 hs.2, sub_le_self _ hs.1, by
        rw [sub_sub_cancel]⟩))
  · rintro (((⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩) | ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩) |
      ⟨i, σ, hσ, rfl⟩)
    · exact Or.inl (mem_image_of_mem _ (hK₁ ▸ Or.inl ⟨i, s, rfl⟩))
    · exact Or.inl (mem_image_of_mem _ (hK₁ ▸ Or.inr ⟨j, s, ⟨h0, h1⟩, rfl⟩))
    · exact Or.inr (mem_image_of_mem _ (hK₂ ▸ Or.inl ⟨i, s, rfl⟩))
    · exact Or.inr (mem_image_of_mem _ (hK₂ ▸ Or.inr ⟨j, 1 - s,
        ⟨sub_nonneg.2 h1, sub_le_self _ h0⟩, rfl⟩))
    · exact hseam i σ hσ

end FurtherTheorems.GraphLikeBasis

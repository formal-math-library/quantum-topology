import Canon.Lemmas.Links2.CollarGluing.Basic

/-!
# Gluing three manifolds in a row: the change of brackets is a diffeomorphism

Let `c` glue `X₁` and `X₂` along `Y`, let `c'` glue `X₂` and `X₃` along `Y'`, let `l` glue
`X₁ ∪ X₂` and `X₃` along `Y'` and let `r` glue `X₁` and `X₂ ∪ X₃` along `Y`, with collars that
agree near `Y` and near `Y'`.

## Main results

* `Published2.CollarGluing.left_ne_right`: the copies of `Y` and `Y'` in `X₂` are disjoint.
* `Published2.CollarGluing.isLocalDiffeomorph_of_rebracket`: a map from `(X₁ ∪ X₂) ∪ X₃` to
  `X₁ ∪ (X₂ ∪ X₃)` that is the identity on `X₁`, `X₂` and `X₃` is a local diffeomorphism.
-/

noncomputable section

namespace Published2.CollarGluing

open Set Function Topology Manifold
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ E'' H''}
  {X₁ X₂ X₃ Y Y' : Type*} [TopologicalSpace X₁] [ChartedSpace H X₁] [IsManifold I ∞ X₁]
  [TopologicalSpace X₂] [ChartedSpace H X₂] [IsManifold I ∞ X₂]
  [TopologicalSpace X₃] [ChartedSpace H X₃] [IsManifold I ∞ X₃]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace H'' Y'] [IsManifold J' ∞ Y']

section Bicollar

variable (c : CollarGluing I J X₁ X₂ Y)

/-- The two sides of the two-sided collar depend continuously on the point. -/
theorem tendsto_halfLineMk (y : Y) (ε : ℝ → ℝ) (hε : Continuous ε) (h0 : ε 0 = 0) :
    Filter.Tendsto (fun p : ℝ × Y => (halfLineMk (ε p.1), p.2)) (𝓝 (0, y))
      (𝓝 ((0, y) : EuclideanHalfSpace 1 × Y)) := by
  have h : Continuous fun p : ℝ × Y => (halfLineMk (ε p.1), p.2) :=
    (continuous_halfLineMk.comp (hε.comp continuous_fst)).prodMk continuous_snd
  have h' := h.tendsto (0, y)
  simpa only [h0, CollarPieces.halfLineMk_zero] using h'

/-- No neighbourhood of a point of `Y` in the glued space lies in the second manifold. -/
theorem not_range_inr_mem_nhds (y : Y) : range c.inr ∉ 𝓝 (c.inl (c.left (0, y))) := by
  intro h
  rw [← c.bicollar_zero] at h
  have h1 := (c.isOpenEmbedding_bicollar.continuous.tendsto (0, y)).eventually h
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, c.bicollar (s, y) ∈ range c.inr :=
    ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0, y) rfl).eventually h1
  have h3 : ∀ᶠ s : ℝ in 𝓝[<] 0, c.bicollar (s, y) ∈ range c.inr := nhdsWithin_le_nhds h2
  obtain ⟨s, ⟨x, hx⟩, hs⟩ := (h3.and self_mem_nhdsWithin).exists
  exact absurd (c.inr_eq_bicollar_iff.1 hx).1 (not_le.2 hs)

end Bicollar

variable {c : CollarGluing I J X₁ X₂ Y} {c' : CollarGluing I J' X₂ X₃ Y'}
  {l : CollarGluing I J' c.Space X₃ Y'} {r : CollarGluing I J X₁ c'.Space Y}

/-- If the collar of `Y'` in `X₁ ∪ X₂` is the one in `X₂` near `Y'`, then the copies of `Y` and
`Y'` in `X₂` are disjoint. -/
theorem left_ne_right (h : ∀ y, ∀ᶠ p in 𝓝 (0, y), l.left p = c.inr (c'.left p)) (y : Y) (y' : Y') :
    c'.left (0, y') ≠ c.right (0, y) := by
  intro hy
  apply c.not_range_inr_mem_nhds y
  rw [c.inl_left_zero, ← hy, ← (h y').self_of_nhds]
  refine Filter.mem_of_superset
    (l.isLocalDiffeomorph_left.isOpenMap.image_mem_nhds (h y')) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, hp.symm⟩

/-- A map from `(X₁ ∪ X₂) ∪ X₃` to `X₁ ∪ (X₂ ∪ X₃)` that is the identity on the three manifolds
is a local diffeomorphism when the collars agree near `Y` and near `Y'`. -/
theorem isLocalDiffeomorph_of_rebracket
    (h₁ : ∀ y, ∀ᶠ p in 𝓝 (0, y), l.left p = c.inr (c'.left p))
    (h₂ : ∀ y, ∀ᶠ p in 𝓝 (0, y), l.right p = c'.right p)
    (h₃ : ∀ y, ∀ᶠ p in 𝓝 (0, y), r.left p = c.left p)
    (h₄ : ∀ y, ∀ᶠ p in 𝓝 (0, y), r.right p = c'.inl (c.right p))
    {f : l.Space → r.Space} (f₁ : ∀ x, f (l.inl (c.inl x)) = r.inl x)
    (f₂ : ∀ x, f (l.inl (c.inr x)) = r.inr (c'.inl x)) (f₃ : ∀ x, f (l.inr x) = r.inr (c'.inr x)) :
    IsLocalDiffeomorph I I ∞ f := by
  have hl : ∀ y, l.left (0, y) = c.inr (c'.left (0, y)) := fun y => (h₁ y).self_of_nhds
  have hl' : ∀ y, l.right (0, y) = c'.right (0, y) := fun y => (h₂ y).self_of_nhds
  have hr : ∀ y, r.left (0, y) = c.left (0, y) := fun y => (h₃ y).self_of_nhds
  have hr' : ∀ y, r.right (0, y) = c'.inl (c.right (0, y)) := fun y => (h₄ y).self_of_nhds
  refine l.isLocalDiffeomorph_iff.2 ⟨fun p hp => ?_, fun x hx => ?_, fun y => ?_⟩
  · rcases c.exists_inl_or_inr_or_seam p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · refine isLocalDiffeomorphAt_of_eventually_comp_eq (c.isLocalDiffeomorphAt_inl hx)
        (r.isLocalDiffeomorphAt_inl (x := x) ?_) (.of_forall f₁)
      simpa only [hr] using hx
    · have hx' : x ∉ range fun y => c'.left (0, y) := by
        rintro ⟨y, rfl⟩
        exact hp ⟨y, hl y⟩
      refine isLocalDiffeomorphAt_of_eventually_comp_eq (c.isLocalDiffeomorphAt_inr hx)
        ((c'.isLocalDiffeomorphAt_inl hx').comp I r.Space (r.isLocalDiffeomorphAt_inr ?_))
        (.of_forall f₂)
      rintro ⟨y, hy⟩
      exact hx ⟨y, c'.injective_inl ((hr' y).symm.trans hy)⟩
    · refine isLocalDiffeomorphAt_of_eventually_comp_eq (c.isLocalDiffeomorph_bicollar (0, y))
        (r.isLocalDiffeomorph_bicollar (0, y)) ?_
      filter_upwards [(tendsto_halfLineMk y _ continuous_neg neg_zero).eventually (h₃ y),
        (tendsto_halfLineMk y _ continuous_id rfl).eventually (h₄ y)] with ⟨s, z⟩ hs hs'
      rcases le_total s 0 with h | h
      · rw [comp_apply, c.bicollar_of_nonpos h, r.bicollar_of_nonpos h, f₁]
        exact congrArg r.inl hs.symm
      · rw [comp_apply, c.bicollar_of_nonneg h, r.bicollar_of_nonneg h, f₂]
        exact congrArg r.inr hs'.symm
  · have hx' : x ∉ range fun y => c'.right (0, y) := by simpa only [hl'] using hx
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((c'.isLocalDiffeomorphAt_inr hx').comp I r.Space (r.isLocalDiffeomorphAt_inr ?_))
      (.of_forall fun x => (f₃ x).symm)
    rintro ⟨y, hy⟩
    obtain ⟨y', -, rfl⟩ := c'.inl_eq_inr_iff.1 ((hr' y).symm.trans hy)
    exact hx' ⟨y', rfl⟩
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((c'.isLocalDiffeomorph_bicollar (0, y)).comp I r.Space (r.isLocalDiffeomorphAt_inr ?_)) ?_
    · rintro ⟨y', hy'⟩
      rw [c'.bicollar_zero] at hy'
      exact left_ne_right h₁ y' y (c'.injective_inl ((hr' y').symm.trans hy')).symm
    · filter_upwards [(tendsto_halfLineMk y _ continuous_neg neg_zero).eventually (h₁ y),
        (tendsto_halfLineMk y _ continuous_id rfl).eventually (h₂ y)] with ⟨s, z⟩ hs hs'
      rcases le_total s 0 with h | h
      · rw [comp_apply, comp_apply, c'.bicollar_of_nonpos h, l.bicollar_of_nonpos h, ← f₂]
        exact congrArg (f ∘ l.inl) hs.symm
      · rw [comp_apply, comp_apply, c'.bicollar_of_nonneg h, l.bicollar_of_nonneg h, ← f₃]
        exact congrArg (f ∘ l.inr) hs'.symm

end Published2.CollarGluing

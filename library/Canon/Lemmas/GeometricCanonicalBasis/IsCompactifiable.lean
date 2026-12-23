import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekBaseChange
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Compactifiable morphisms

We show that immersions and good morphisms are compactifiable, and that the compactifiable morphisms
are stable under compositions with immersions on one side and with good morphisms on the other, and
under fibre products.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Y S : Scheme.{u}}

/-- Good morphisms are compactifiable. -/
theorem IsGood.isCompactifiable {f : X ⟶ S} (hf : IsGood ℓ k f) (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] : IsCompactifiable ℓ k f :=
  ⟨⟨X, 𝟙 X, f, inferInstance, inferInstance, hf, Category.id_comp f⟩, s, ‹_›, ‹_›⟩

/-- The composition of an immersion and a compactifiable morphism is compactifiable. -/
theorem IsCompactifiable.comp_of_isImmersion (i : X ⟶ Y) [IsImmersion i] (f : Y ⟶ S)
    [h : IsCompactifiable ℓ k f] : IsCompactifiable ℓ k (i ≫ f) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨c⟩ := h.nonempty_compactification
  have := isNoetherian_of_finiteType s
  have := c.isGood.isProper
  have := isNoetherian_of_finiteType c.π
  let j := i ≫ c.ι
  have : TopologicalSpace.NoetherianSpace X := j.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  refine ⟨⟨j.image, j.toImage, j.imageι ≫ c.π, inferInstance,
    quasiCompact_of_noetherianSpace_source _, MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _
      (.of_isClosedImmersion _) c.isGood, ?_⟩, s, ‹_›, ‹_›⟩
  rw [Scheme.Hom.toImage_imageι_assoc, Category.assoc, c.ι_π]

/-- Immersions into schemes of finite type over `k` are compactifiable. -/
theorem IsCompactifiable.of_isImmersion (i : X ⟶ S) [IsImmersion i] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] : IsCompactifiable ℓ k i :=
  have := (IsGood.of_isClosedImmersion (𝟙 S)).isCompactifiable (ℓ := ℓ) s
  Category.comp_id i ▸ comp_of_isImmersion i (𝟙 S)

variable (k) in
/-- A scheme is of finite type over `k` if it has a morphism of finite type to the spectrum. -/
class IsOfFiniteType (S : Scheme.{u}) : Prop where
  exists_locallyOfFiniteType : ∃ s : S ⟶ Spec (.of k), LocallyOfFiniteType s ∧ QuasiCompact s

section Instances

instance (i : X ⟶ S) [IsImmersion i] [h : IsOfFiniteType k S] : IsCompactifiable ℓ k i := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  exact .of_isImmersion i s

instance (i : X ⟶ Y) [IsImmersion i] (f : Y ⟶ S) [IsCompactifiable ℓ k f] :
    IsCompactifiable ℓ k (i ≫ f) :=
  .comp_of_isImmersion i f

instance (n : Type u) [Finite n] [h : IsOfFiniteType k S] : IsOfFiniteType k 𝔸(n; S) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  exact ⟨𝔸(n; S) ↘ S ≫ s, inferInstance, inferInstance⟩

instance (U : S.Opens) [h : IsOfFiniteType k S] : IsOfFiniteType k U := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := isNoetherian_of_finiteType s
  exact ⟨U.ι ≫ s, inferInstance, inferInstance⟩

end Instances

/-- The composition of a compactifiable morphism and a good morphism is compactifiable. -/
theorem IsCompactifiable.comp_of_isGood (f : X ⟶ Y) [h : IsCompactifiable ℓ k f] {g : Y ⟶ S}
    (hg : IsGood ℓ k g) (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] :
    IsCompactifiable ℓ k (f ≫ g) := by
  obtain ⟨c⟩ := h.nonempty_compactification
  exact ⟨⟨c.scheme, c.ι, c.π ≫ g, inferInstance, inferInstance,
    MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ c.isGood hg, by rw [← Category.assoc, c.ι_π]⟩,
      s, ‹_›, ‹_›⟩

/-- The fibre product of two compactifiable morphisms is compactifiable. -/
theorem IsCompactifiable.of_isPullback_comp {X' S' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback g' f' f g) [hf : IsCompactifiable ℓ k f]
    [hg : IsCompactifiable ℓ k g] : IsCompactifiable ℓ k (f' ≫ g) := by
  obtain ⟨s, _, _⟩ := hg.exists_locallyOfFiniteType
  obtain ⟨c⟩ := hf.nonempty_compactification
  obtain ⟨d⟩ := hg.nonempty_compactification
  obtain ⟨c', h, -, sq'⟩ := c.exists_isPullback sq
  let i := pullback.lift h (c'.π ≫ d.ι) (by rw [Category.assoc, d.ι_π, sq'.w])
  have hi : IsPullback i c'.π (pullback.snd c.π d.π) d.ι :=
    .of_right (by rwa [pullback.lift_fst, d.ι_π]) (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hi.flip inferInstance
  have h' := MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) (.of_hasPullback c.π d.π)
    c.isGood
  have := (MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ h' d.isGood).isCompactifiable s
  have hc : (c'.ι ≫ i) ≫ pullback.snd c.π d.π ≫ d.π = f' ≫ g := by
    rw [Category.assoc, hi.w_assoc, d.ι_π, ← Category.assoc, c'.ι_π]
  exact hc ▸ comp_of_isImmersion (c'.ι ≫ i) (pullback.snd c.π d.π ≫ d.π)

end ComparisonTheorems.GeometricCanonicalBasis

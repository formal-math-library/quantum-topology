import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal

/-!
# Compactifications

Let `X` be an open subscheme of two schemes `P` and `P'` that are good over `S`. Then `X` is an open
subscheme of a scheme that is good over `P` and over `P'`: the closure of `X` in the fibre product.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X P P' S T : Scheme.{u}}

/-- Let `c` be a dense open immersion, `t` a separated morphism and `a` a closed immersion into an
open subscheme of the target of `t` such that the square commutes. Then the image of `c` is the
inverse image of this open subscheme under `t`. -/
theorem isPullback_of_isClosedImmersion {c : X ⟶ T} {t : T ⟶ P} {a : X ⟶ P'} {j : P' ⟶ P}
    [IsOpenImmersion c] [IsDominant c] [IsSeparated t] [IsClosedImmersion a] [IsOpenImmersion j]
    (w : c ≫ t = a ≫ j) : IsPullback c a t j := by
  let s := pullback.lift c a w
  have h₁ : s ≫ pullback.fst t j = c := pullback.lift_fst _ _ _
  have h₂ : s ≫ pullback.snd t j = a := pullback.lift_snd _ _ _
  have : IsOpenImmersion (s ≫ pullback.fst t j) := h₁ ▸ ‹_›
  have : IsOpenImmersion s := .of_comp s (pullback.fst t j)
  have : IsClosedImmersion (s ≫ pullback.snd t j) := h₂ ▸ inferInstance
  have : IsClosedImmersion s := .of_comp s (pullback.snd t j)
  have : Surjective s := by
    refine ⟨Set.range_eq_univ.1 ?_⟩
    rw [← s.isClosedEmbedding.isClosed_range.closure_eq]
    refine Dense.closure_eq fun x ↦ mem_closure_iff.2 fun O hO hx ↦ ?_
    obtain ⟨_, ⟨y, hy, hyz⟩, z, rfl⟩ := mem_closure_iff.1 (c.denseRange (pullback.fst t j x)) _
      ((pullback.fst t j).isOpenEmbedding.isOpenMap O hO) ⟨x, hx, rfl⟩
    rw [← h₁] at hyz
    exact ⟨y, hy, z, ((pullback.fst t j).isOpenEmbedding.injective hyz).symm⟩
  have : IsIso s := (isIso_iff_isOpenImmersion_and_surjective s).2 ⟨‹_›, ‹_›⟩
  exact .of_iso_pullback ⟨w⟩ (asIso s) h₁ h₂

/-- Let `c` be a dense open immersion and let `t` be a separated morphism such that the composition
is an open immersion. Then the inverse image of its image under `t` is the image of `c`. -/
theorem isPullback_of_isDominant {c : X ⟶ T} {t : T ⟶ P} {j : X ⟶ P} [IsOpenImmersion c]
    [IsDominant c] [IsSeparated t] [IsOpenImmersion j] (h : c ≫ t = j) :
    IsPullback c (𝟙 X) t j :=
  isPullback_of_isClosedImmersion (by rw [h, Category.id_comp])

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- Two compactifications are dominated by a third one. -/
theorem exists_isPullback_isGood {j : X ⟶ P} {p : P ⟶ S} {j' : X ⟶ P'} {p' : P' ⟶ S}
    [IsOpenImmersion j] [IsOpenImmersion j'] (w : j ≫ p = j' ≫ p') (hp : IsGood ℓ k p)
    (hp' : IsGood ℓ k p') [IsNoetherian S] :
    ∃ (T : Scheme.{u}) (c : X ⟶ T) (t : T ⟶ P) (t' : T ⟶ P'), IsOpenImmersion c ∧
      QuasiCompact c ∧ IsGood ℓ k t ∧ IsGood ℓ k t' ∧ t ≫ p = t' ≫ p' ∧
        IsPullback c (𝟙 X) t j ∧ IsPullback c (𝟙 X) t' j' := by
  have := hp.isProper
  have := hp'.isProper
  have := isNoetherian_of_finiteType (pullback.fst p p' ≫ p)
  let c := pullback.lift j j' w
  have h : c ≫ pullback.fst p p' = j := pullback.lift_fst _ _ _
  have h' : c ≫ pullback.snd p p' = j' := pullback.lift_snd _ _ _
  have : IsImmersion (c ≫ pullback.fst p p') := h ▸ inferInstance
  have : IsImmersion c := .of_comp c (pullback.fst p p')
  have := isNoetherian_of_finiteType p
  have : TopologicalSpace.NoetherianSpace X := j.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact c := quasiCompact_of_noetherianSpace_source c
  refine ⟨c.image, c.toImage, c.imageι ≫ pullback.fst p p', c.imageι ≫ pullback.snd p p',
    inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ (.of_isClosedImmersion _)
      (MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _)
        (IsPullback.of_hasPullback p p').flip hp')
  · exact MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ (.of_isClosedImmersion _)
      (MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) (IsPullback.of_hasPullback p p') hp)
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · exact isPullback_of_isDominant (by rw [Scheme.Hom.toImage_imageι_assoc, h])
  · exact isPullback_of_isDominant (by rw [Scheme.Hom.toImage_imageι_assoc, h'])

end ComparisonTheorems.GeometricCanonicalBasis

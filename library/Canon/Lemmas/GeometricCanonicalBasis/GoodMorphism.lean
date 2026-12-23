import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex

/-!
# Good morphisms

Let `k` be a field. A proper morphism is good if, after every base change to a scheme of finite type
over `k`, the direct image of complexes keeps constructible complexes and commutes with base change
on them.

## Main definitions

* `IsGood`: good morphisms.

## Main results

* Base changes and compositions of good morphisms are good.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] {P Q S P' Q' S' : Scheme.{u}}

/-- A base change of a composition is the composition of base changes. -/
theorem exists_isPullback_comp {p : P ⟶ S} {q : Q ⟶ P} {r' : Q' ⟶ S'} {g' : Q' ⟶ Q} {g : S' ⟶ S}
    (sq : IsPullback g' r' (q ≫ p) g) :
    ∃ (P' : Scheme.{u}) (h : P' ⟶ P) (p' : P' ⟶ S') (q' : Q' ⟶ P'),
      q' ≫ p' = r' ∧ IsPullback h p' p g ∧ IsPullback g' q' q h := by
  have w : (g' ≫ q) ≫ p = r' ≫ g := by rw [Category.assoc, sq.w]
  refine ⟨pullback p g, pullback.fst p g, pullback.snd p g, pullback.lift (g' ≫ q) r' w,
    pullback.lift_snd _ _ _, .of_hasPullback p g, .of_bot ?_ (pullback.lift_fst _ _ _).symm
      (.of_hasPullback p g)⟩
  rwa [pullback.lift_snd]

/-- A morphism `p : P ⟶ S` is good if it is proper and if the direct images along its base changes
to schemes of finite type over `k` keep constructible complexes and commute with base changes of
finite type on them. -/
structure IsGood (p : P ⟶ S) : Prop where
  isProper : IsProper p
  isConstructible_pushforward {P' S' : Scheme.{u}} {g' : P' ⟶ P} {p' : P' ⟶ S'} {g : S' ⟶ S}
    (sq : IsPullback g' p' p g) (s : S' ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    {K : AdicComplex ℓ P'} (hK : K.IsConstructible) :
    ((AdicComplex.pushforward ℓ p').obj K).IsConstructible
  isIso_baseChange {P' S' P'' S'' : Scheme.{u}} {g' : P' ⟶ P} {p' : P' ⟶ S'} {g : S' ⟶ S}
    {h' : P'' ⟶ P'} {p'' : P'' ⟶ S''} {h : S'' ⟶ S'} (sq : IsPullback g' p' p g)
    (sq' : IsPullback h' p'' p' h) (s : S' ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    [LocallyOfFiniteType h] [QuasiCompact h] {K : AdicComplex ℓ P'} (hK : K.IsConstructible) :
    IsIso ((AdicComplex.baseChange sq'.w).app K)

instance : MorphismProperty.IsStableUnderBaseChange (@IsGood ℓ _ k _) where
  of_isPullback sq hp :=
    { isProper := MorphismProperty.of_isPullback sq hp.isProper
      isConstructible_pushforward := fun sq' s _ _ _ hK ↦
        hp.isConstructible_pushforward (sq'.paste_horiz sq) s hK
      isIso_baseChange := fun sq' sq'' s _ _ _ _ _ hK ↦
        hp.isIso_baseChange (sq'.paste_horiz sq) sq'' s hK }

instance : MorphismProperty.IsStableUnderComposition (@IsGood ℓ _ k _) where
  comp_mem q p hq hp :=
    { isProper := by
        have := hq.isProper
        have := hp.isProper
        infer_instance
      isConstructible_pushforward := fun sq s _ _ K hK ↦ by
        obtain ⟨P', h, p', q', rfl, sq₁, sq₂⟩ := exists_isPullback_comp sq
        have : IsProper p' := MorphismProperty.of_isPullback sq₁ hp.isProper
        exact ObjectProperty.prop_of_iso _ ((AdicComplex.pushforwardComp' rfl).app K)
          (hp.isConstructible_pushforward sq₁ s
            (hq.isConstructible_pushforward sq₂ (p' ≫ s) hK))
      isIso_baseChange := fun sq sq' s _ _ _ _ K hK ↦ by
        obtain ⟨P', h, p', q', rfl, sq₁, sq₂⟩ := exists_isPullback_comp sq
        obtain ⟨P'', h', p'', q'', rfl, sq₁', sq₂'⟩ := exists_isPullback_comp sq'
        have : IsProper p' := MorphismProperty.of_isPullback sq₁ hp.isProper
        have : LocallyOfFiniteType h' := MorphismProperty.of_isPullback sq₁'.flip ‹_›
        have : QuasiCompact h' := MorphismProperty.of_isPullback sq₁'.flip ‹_›
        have := hq.isIso_baseChange sq₂ sq₂' (p' ≫ s) hK
        exact (AdicComplex.isIso_baseChange_comp_iff rfl rfl sq₂'.w sq₁'.w sq'.w K).2
          (hp.isIso_baseChange sq₁ sq₁' s (hq.isConstructible_pushforward sq₂ (p' ≫ s) hK)) }

end ComparisonTheorems.GeometricCanonicalBasis

import Canon.Lemmas.GeometricCanonicalBasis.Compactification
import Canon.Lemmas.GeometricCanonicalBasis.ExtendByZeroExchange

/-!
# Direct images do not depend on the compactification

Let `X` be an open subscheme of a scheme `P` that is good over `S`. We show that the direct image to
`S` of the extension by zero to `P` of a constructible complex on `X` depends on `P` only up to a
natural isomorphism.

## Main results

* `AdicComplex.nonempty_extendByZero_iso`: the functors for two schemes `P` and `P'` are isomorphic.
* `AdicComplex.nonempty_iso_of_isGood`: the same for a single complex.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X P P' S T : Scheme.{u}}

namespace AdicComplex

/-- The direct image along a good morphism keeps constructible complexes. -/
theorem _root_.ComparisonTheorems.GeometricCanonicalBasis.IsGood.keepsConstructible {p : P ⟶ S}
    (hp : IsGood ℓ k p) (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] :
    KeepsConstructible (pushforward ℓ p) :=
  ⟨fun hK ↦ hp.isConstructible_pushforward (IsPullback.id_horiz p) s hK⟩

variable {j : X ⟶ P} {p : P ⟶ S} {c : X ⟶ T} {t : T ⟶ P} [IsOpenImmersion j] [QuasiCompact j]
  [IsOpenImmersion c] [QuasiCompact c] (sq : IsPullback c (𝟙 X) t j)

/-- Let `X` be open in `P` and in a scheme `T` over `P`, and let it be its own inverse image in `T`.
The extension by zero to `P` maps to the direct image of the extension by zero to `T`. -/
noncomputable def extendByZeroToPushforward :
    extendByZero ℓ j ⟶ extendByZero ℓ c ⋙ pushforward ℓ t :=
  Functor.whiskerRight (pushforwardId ℓ).inv (extendByZero ℓ j) ≫ exchange sq

/-- The extension by zero to `P` is the direct image of the extension by zero to `T` if `T` is good
over `P`. -/
theorem isIso_extendByZeroToPushforward (ht : IsGood ℓ k t) (s : P ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    IsIso ((extendByZeroToPushforward sq).app K) := by
  have := isIso_exchange sq ht s hK
  rw [extendByZeroToPushforward, NatTrans.comp_app]
  infer_instance

/-- Let `X` be open in `P` and in `P'`. If `P` and `P'` are good over `S`, then the direct images of
extensions by zero from `X` agree on constructible complexes. -/
theorem nonempty_extendByZero_iso {j' : X ⟶ P'} {p' : P' ⟶ S} [IsOpenImmersion j']
    [QuasiCompact j'] (w : j ≫ p = j' ≫ p') (hp : IsGood ℓ k p) (hp' : IsGood ℓ k p')
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    [KeepsConstructible (pushforward ℓ p)] [KeepsConstructible (pushforward ℓ p')] :
    Nonempty (restrictConstructible (extendByZero ℓ j ⋙ pushforward ℓ p) ≅
      restrictConstructible (extendByZero ℓ j' ⋙ pushforward ℓ p')) := by
  have := isNoetherian_of_finiteType s
  have := hp.isProper
  have := hp'.isProper
  obtain ⟨T, c, t, t', _, _, ht, ht', e, sq, sq'⟩ := exists_isPullback_isGood w hp hp'
  have := ht.keepsConstructible (p ≫ s)
  have := ht'.keepsConstructible (p' ≫ s)
  let e₁ := restrictConstructibleIso (extendByZeroToPushforward sq) fun K hK ↦
    isIso_extendByZeroToPushforward sq ht (p ≫ s) hK
  let e₂ := restrictConstructibleIso (extendByZeroToPushforward sq') fun K hK ↦
    isIso_extendByZeroToPushforward sq' ht' (p' ≫ s) hK
  let e₃ := restrictConstructibleIso (pushforwardSquareIso (ℓ := ℓ) e).hom fun _ _ ↦ inferInstance
  exact ⟨Functor.isoWhiskerRight e₁ (restrictConstructible (pushforward ℓ p)) ≪≫
    Functor.isoWhiskerLeft (restrictConstructible (extendByZero ℓ c)) e₃ ≪≫
      (Functor.isoWhiskerRight e₂ (restrictConstructible (pushforward ℓ p'))).symm⟩

/-- The direct image of an extension by zero does not depend on the compactification. -/
theorem nonempty_iso_of_isGood {j' : X ⟶ P'} {p' : P' ⟶ S} [IsOpenImmersion j'] [QuasiCompact j']
    (w : j ≫ p = j' ≫ p') (hp : IsGood ℓ k p) (hp' : IsGood ℓ k p') (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    Nonempty ((pushforward ℓ p).obj ((extendByZero ℓ j).obj K) ≅
      (pushforward ℓ p').obj ((extendByZero ℓ j').obj K)) := by
  have := hp.keepsConstructible s
  have := hp'.keepsConstructible s
  obtain ⟨e⟩ := nonempty_extendByZero_iso w hp hp' s
  exact ⟨(ObjectProperty.ι _).mapIso (e.app ⟨K, hK⟩)⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

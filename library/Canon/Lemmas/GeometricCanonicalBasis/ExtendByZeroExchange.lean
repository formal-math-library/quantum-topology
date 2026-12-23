import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleFunctor
import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal

/-!
# Extensions by zero and direct images

Let `t : T ⟶ Q` be a morphism and let `t' : T' ⟶ Y` be its restriction to an open subscheme `k` of
`Q`. Extensions by zero along `k` of direct images along `t'` map to direct images along `t` of
extensions by zero. If `t` is good, this is an isomorphism on constructible complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {T T' Q Y Z : Scheme.{u}}

namespace AdicComplex

variable {k' : T' ⟶ T} {t' : T' ⟶ Y} {t : T ⟶ Q} {k : Y ⟶ Q} [IsOpenImmersion k] [QuasiCompact k]
  [IsOpenImmersion k'] [QuasiCompact k'] (sq : IsPullback k' t' t k)

omit [IsOpenImmersion k'] [QuasiCompact k'] in
/-- The base change map along an open immersion is an isomorphism. -/
theorem isIso_baseChange : IsIso (baseChange (ℓ := ℓ) sq.w) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun K ↦ isIso_baseChange_of_isOpenImmersion sq K

/-- The map from the extension by zero of a direct image to the direct image of the extension by
zero. -/
noncomputable def exchange :
    pushforward ℓ t' ⋙ extendByZero ℓ k ⟶ extendByZero ℓ k' ⋙ pushforward ℓ t :=
  have := isIso_baseChange (ℓ := ℓ) sq
  mate (extendByZeroAdjunction ℓ k') (extendByZeroAdjunction ℓ k) (inv (baseChange sq.w))

/-- The map `exchange` is an isomorphism if the direct image of the extension by zero vanishes on a
closed complement. -/
theorem isIso_exchange_of_isZero {i : Z ⟶ Q} [IsClosedImmersion i]
    (h : IsCompl (Set.range i) (Set.range k)) {K : AdicComplex ℓ T'}
    (hK : IsZero ((pullback ℓ i).obj ((pushforward ℓ t).obj ((extendByZero ℓ k').obj K)))) :
    IsIso ((exchange sq).app K) := by
  have h₁ : IsIso ((pullback ℓ i).map ((exchange sq).app K)) :=
    ⟨0, ((isRecollement h).isZero_obj_leftAdjoint (extendByZeroAdjunction ℓ k) _).eq_of_src _ _,
      hK.eq_of_src _ _⟩
  have h₂ : IsIso ((pullback ℓ k).map ((exchange sq).app K)) := by
    have := isIso_baseChange (ℓ := ℓ) sq
    have e := unit_app_comp_map_mate_app (extendByZeroAdjunction ℓ k') (extendByZeroAdjunction ℓ k)
      (inv (baseChange sq.w)) K
    have : IsIso ((extendByZeroAdjunction ℓ k).unit.app ((pushforward ℓ t').obj K) ≫
        (pullback ℓ k).map ((exchange sq).app K)) := by
      rw [exchange, e]
      infer_instance
    exact IsIso.of_isIso_comp_left ((extendByZeroAdjunction ℓ k).unit.app _) _
  exact (isRecollement h).isIso_of_isIso_map _

/-- The map `exchange` is an isomorphism if the direct image of the extension by zero commutes with
base change. -/
theorem isIso_exchange_of_isIso_baseChange {K : AdicComplex ℓ T'} (h : ∀ {Z Z' : Scheme.{u}}
    {i' : Z' ⟶ T} {s : Z' ⟶ Z} {i : Z ⟶ Q} [IsClosedImmersion i] (sq' : IsPullback i' s t i),
      IsIso ((baseChange sq'.w).app ((extendByZero ℓ k').obj K))) :
    IsIso ((exchange sq).app K) := by
  obtain ⟨Z, i, _, hi⟩ := exists_isCompl_range k
  have sq' := IsPullback.of_hasPullback t i
  have := h sq'
  exact isIso_exchange_of_isZero sq hi (((pushforward ℓ _).map_isZero
    ((isRecollement (isCompl_of_isPullback sq'.flip sq.flip hi)).isZero_obj_leftAdjoint
      (extendByZeroAdjunction ℓ k') K)).of_iso (asIso ((baseChange sq'.w).app _)))

/-- For a good morphism the map `exchange` is an isomorphism on constructible complexes. -/
theorem isIso_exchange {F : Type u} [Field F] (ht : IsGood ℓ F t) (s : Q ⟶ Spec (.of F))
    [LocallyOfFiniteType s] [QuasiCompact s] {K : AdicComplex ℓ T'} (hK : K.IsConstructible) :
    IsIso ((exchange sq).app K) :=
  isIso_exchange_of_isIso_baseChange sq fun sq' ↦
    ht.isIso_baseChange (IsPullback.id_horiz t) sq' s (isConstructible_extendByZero k' hK)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

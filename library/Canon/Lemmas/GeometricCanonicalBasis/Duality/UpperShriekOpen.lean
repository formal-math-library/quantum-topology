import Canon.Lemmas.GeometricCanonicalBasis.GoodDescent
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtaleBaseChange

/-!
# Closed subschemes of open subschemes

Let `i : Z ⟶ U` be a morphism to an open subscheme `w : U ⟶ X` such that `i ≫ w` is a closed
immersion. The direct image along `i ≫ w` is the extension by zero of the direct image along `i`.
Hence the right adjoint of the former is the restriction to `U`, followed by the right adjoint of
the latter.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {U V X Z : Scheme.{u}}

/-- The direct image along a morphism vanishes on the open subschemes that do not meet it. -/
theorem isZero_pullback_pushforward_of_weaklyEtale (f : Z ⟶ X) (j : V ⟶ X) [WeaklyEtale j]
    (h : Disjoint (Set.range f) (Set.range j)) (K : AdicComplex ℓ Z) :
    IsZero ((pullback ℓ j).obj ((pushforward ℓ f).obj K)) := by
  have sq := IsPullback.of_hasPullback f j
  have := Scheme.isEmpty_pullback f j h
  have := isIso_baseChange_of_weaklyEtale sq K
  exact ((pushforward ℓ (pullback.snd f j)).map_isZero (isZero_of_isEmpty _)).of_iso
    (asIso ((baseChange sq.w).app K))

variable (i : Z ⟶ U) (w : U ⟶ X) [IsOpenImmersion w] [QuasiCompact w] [IsClosedImmersion (i ≫ w)]

/-- The direct image from a closed subscheme that is contained in an open subscheme is an extension
by zero. -/
theorem nonempty_extendByZero_pushforward_iso :
    Nonempty (pushforward ℓ i ⋙ extendByZero ℓ w ≅ pushforward ℓ (i ≫ w)) := by
  obtain ⟨Z', i', _, h⟩ := exists_isCompl_range w
  obtain ⟨V, hV⟩ := exists_isCompl_range_ι (i ≫ w)
  have hi' : Set.range i' ⊆ Set.range V.ι := by
    rw [← h.symm.compl_eq, ← hV.compl_eq, Set.compl_subset_compl]
    rintro _ ⟨z, rfl⟩
    exact ⟨i z, rfl⟩
  let α := Functor.whiskerLeft (pushforward ℓ (i ≫ w)) (extendByZeroAdjunction ℓ w).counit
  have (K : AdicComplex ℓ Z) : IsIso (α.app K) := by
    have hK : IsZero ((pullback ℓ i').obj ((pushforward ℓ (i ≫ w)).obj K)) :=
      ((pullback ℓ _).map_isZero
        (isZero_pullback_pushforward_of_weaklyEtale _ _ hV.disjoint K)).of_iso
        ((pullbackComp' (IsOpenImmersion.lift_fac V.ι i' hi')).app _)
    have : IsIso ((pullback ℓ i').map (α.app K)) :=
      ⟨0, ((isRecollement h).isZero_obj_leftAdjoint (extendByZeroAdjunction ℓ w) _).eq_of_src _ _,
        hK.eq_of_src _ _⟩
    have : IsIso ((pullback ℓ w).map (α.app K)) :=
      inferInstanceAs (IsIso ((pullback ℓ w).map ((extendByZeroAdjunction ℓ w).counit.app _)))
    exact (isRecollement h).isIso_of_isIso_map _
  have := (NatTrans.isIso_iff_isIso_app α).2 this
  let e : pushforward ℓ i ≅ pushforward ℓ (i ≫ w) ⋙ pullback ℓ w :=
    (Functor.isoWhiskerLeft (pushforward ℓ i)
      (asIso (pullbackPushforwardAdjunction ℓ w).counit)).symm ≪≫
        Functor.isoWhiskerRight (pushforwardComp' rfl) (pullback ℓ w)
  exact ⟨Functor.isoWhiskerRight e (extendByZero ℓ w) ≪≫ asIso α⟩

/-- Let `i : Z ⟶ U` be a closed subscheme of an open subscheme `w : U ⟶ X` that is closed in `X` as
well. Then `(i ≫ w)^!` is `i^! w^*`. -/
theorem nonempty_upperShriek_iso [(pushforward ℓ i).IsLeftAdjoint]
    [(pushforward ℓ (i ≫ w)).IsLeftAdjoint] :
    Nonempty (pullback ℓ w ⋙ upperShriek ℓ i ≅ upperShriek ℓ (i ≫ w)) := by
  obtain ⟨e⟩ := nonempty_extendByZero_pushforward_iso (ℓ := ℓ) i w
  exact ⟨(((upperShriekAdjunction ℓ i).comp (extendByZeroAdjunction ℓ w)).ofNatIsoLeft
    e).rightAdjointUniq (upperShriekAdjunction ℓ (i ≫ w))⟩

end ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

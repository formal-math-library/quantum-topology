import Canon.Lemmas.GeometricCanonicalBasis.Recollement.BaseChange

/-!
# The extension by zero

The extension by zero from an open subscheme commutes with every base change, and it keeps the
degrees of complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- Let `L'` and `L` be fully faithful. The right adjoint `R` of `L` maps the mate of an isomorphism
`R' ⋙ G ⟶ H ⋙ R` to an isomorphism. -/
theorem isIso_map_mate_app {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] {L' : A ⥤ A'} {R' : A' ⥤ A} {L : B ⥤ B'} {R : B' ⥤ B} (adj' : L' ⊣ R')
    (adj : L ⊣ R) {G : A ⥤ B} {H : A' ⥤ B'} [L'.Full] [L'.Faithful] [L.Full] [L.Faithful]
    (σ : R' ⋙ G ⟶ H ⋙ R) [IsIso σ] (K : A) : IsIso (R.map ((mate adj' adj σ).app K)) := by
  rw [← isIso_comp_left_iff (adj.unit.app (G.obj K)), unit_app_comp_map_mate_app]
  infer_instance

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U X' U' : Scheme.{u}} {g' : U' ⟶ U} {j' : U' ⟶ X'} {j : U ⟶ X}
  {g : X' ⟶ X} [IsOpenImmersion j] [QuasiCompact j] [IsOpenImmersion j'] [QuasiCompact j']

namespace AdicComplex

/-- The inverse images along the two sides of a commutative square. -/
noncomputable def pullbackSquareIso (w : g' ≫ j = j' ≫ g) :
    pullback ℓ j ⋙ pullback ℓ g' ≅ pullback ℓ g ⋙ pullback ℓ j' :=
  (pullbackComp' w).symm ≪≫ pullbackComp' rfl

/-- The base change map `j'_! g'^* K ⟶ g^* j_! K` of a commutative square. -/
noncomputable def extendByZeroBaseChange (w : g' ≫ j = j' ≫ g) :
    pullback ℓ g' ⋙ extendByZero ℓ j' ⟶ extendByZero ℓ j ⋙ pullback ℓ g :=
  mate (extendByZeroAdjunction ℓ j) (extendByZeroAdjunction ℓ j') (pullbackSquareIso w).hom

/-- The base change morphism of extension by zero is the mate of the isomorphism of inverse images.
-/
theorem extendByZeroBaseChange_eq (w : g' ≫ j = j' ≫ g) : extendByZeroBaseChange w =
    mate (extendByZeroAdjunction ℓ j) (extendByZeroAdjunction ℓ j') (pullbackSquareIso w).hom :=
  rfl

/-- The extension by zero commutes with base change. -/
theorem isIso_extendByZeroBaseChange (sq : IsPullback g' j' j g) (K : AdicComplex ℓ U) :
    IsIso ((extendByZeroBaseChange sq.w).app K) := by
  obtain ⟨Z, i, _, h⟩ := exists_isCompl_range j
  have sq' := (IsPullback.of_hasPullback g i).flip
  have h' := isRecollement (ℓ := ℓ) (isCompl_of_isPullback sq' sq h)
  have h₁ := h'.isZero_obj_leftAdjoint (extendByZeroAdjunction ℓ j') ((pullback ℓ g').obj K)
  have h₂ := ((pullback ℓ (Limits.pullback.snd g i)).map_isZero
    ((isRecollement h).isZero_obj_leftAdjoint (extendByZeroAdjunction ℓ j) K)).of_iso
      ((pullbackSquareIso sq'.w).symm.app _)
  have : IsIso ((pullback ℓ (Limits.pullback.fst g i)).map
      ((extendByZeroBaseChange sq.w).app K)) :=
    ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  have : IsIso ((pullback ℓ j').map ((extendByZeroBaseChange sq.w).app K)) := by
    rw [extendByZeroBaseChange_eq]
    exact isIso_map_mate_app _ _ _ K
  exact h'.isIso_of_isIso_map _

variable (j) in
/-- The extension by zero of a complex has cohomology in the degrees in which the complex has. -/
theorem isZero_homology_extendByZero {K : AdicComplex ℓ U} {n : ℤ}
    (hK : IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj K)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj ((extendByZero ℓ j).obj K)) := by
  obtain ⟨Z, i, _, h⟩ := exists_isCompl_range j
  refine isZero_homology_of_isCompl h ?_ (hK.of_iso ?_)
  · exact (DerivedCategory.Plus.homologyFunctor _ n).map_isZero
      ((isRecollement h).isZero_obj_leftAdjoint (extendByZeroAdjunction ℓ j) K)
  · exact (DerivedCategory.Plus.homologyFunctor _ n).mapIso
      (asIso ((extendByZeroAdjunction ℓ j).unit.app K)).symm

instance (K : AdicComplex ℓ U) (n : ℤ) [K.IsGE n] : ((extendByZero ℓ j).obj K).IsGE n :=
  (plus_isGE_iff _ n).2 fun m hm ↦ isZero_homology_extendByZero j ((plus_isGE_iff K n).1 ‹_› m hm)

instance (K : AdicComplex ℓ U) (n : ℤ) [K.IsLE n] : ((extendByZero ℓ j).obj K).IsLE n :=
  (plus_isLE_iff _ n).2 fun m hm ↦ isZero_homology_extendByZero j ((plus_isLE_iff K n).1 ‹_› m hm)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

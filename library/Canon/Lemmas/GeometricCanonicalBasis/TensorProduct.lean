import Canon.Lemmas.GeometricCanonicalBasis.KFlat
import Canon.FurtherNotions.GeometricCanonicalBasis.DerivedTensor

/-!
# Derived tensor products of complexes with `ℓ`-adic coefficients

Basic properties of derived tensor products: they are unique up to isomorphism, symmetric, invariant
under isomorphisms and compatible with shifts and direct sums.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HomologicalComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {K L M K' L' M' : AdicComplex ℓ X}

namespace AdicComplex.IsTensorProduct

/-- The derived tensor product depends only on the isomorphism classes of the factors, and it is
unique up to isomorphism. -/
theorem nonempty_iso (h : IsTensorProduct K L M) (h' : IsTensorProduct K' L' M') (e : K ≅ K')
    (f : L ≅ L') : Nonempty (M ≅ M') := by
  obtain ⟨P, Q, hP, hQ, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  obtain ⟨P', Q', hP', hQ', ⟨a'⟩, ⟨b'⟩, ⟨c'⟩⟩ := h'
  obtain ⟨g⟩ := nonempty_tensorObj_iso₂ hQ hP'
    (a ≪≫ DerivedCategory.Plus.ι.mapIso e ≪≫ a'.symm)
    (b ≪≫ DerivedCategory.Plus.ι.mapIso f ≪≫ b'.symm)
  exact ⟨DerivedCategory.Plus.ι.preimageIso (c.symm ≪≫ g ≪≫ c')⟩

/-- Derived tensor products are invariant under isomorphisms. -/
theorem of_iso (h : IsTensorProduct K L M) (e : K ≅ K') (f : L ≅ L') (g : M ≅ M') :
    IsTensorProduct K' L' M' := by
  obtain ⟨P, Q, hP, hQ, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  exact ⟨P, Q, hP, hQ, ⟨a ≪≫ DerivedCategory.Plus.ι.mapIso e⟩,
    ⟨b ≪≫ DerivedCategory.Plus.ι.mapIso f⟩, ⟨c ≪≫ DerivedCategory.Plus.ι.mapIso g⟩⟩

/-- The derived tensor product is symmetric. -/
theorem symm (h : IsTensorProduct K L M) : IsTensorProduct L K M := by
  obtain ⟨P, Q, hP, hQ, a, b, ⟨c⟩⟩ := h
  exact ⟨Q, P, hQ, hP, b, a, ⟨DerivedCategory.Q.mapIso (tensorComplexBraiding Q P) ≪≫ c⟩⟩

/-- The derived tensor product commutes with shifts. -/
theorem shift (h : IsTensorProduct K L M) (n : ℤ) : IsTensorProduct (K⟦n⟧) L (M⟦n⟧) := by
  obtain ⟨P, Q, hP, hQ, ⟨a⟩, b, ⟨c⟩⟩ := h
  exact ⟨P⟦n⟧, Q, isKFlat_shift hP n, hQ,
    ⟨(DerivedCategory.Q.commShiftIso n).app P ≪≫ (shiftFunctor _ n).mapIso a ≪≫
      ((DerivedCategory.Plus.ι.commShiftIso n).app K).symm⟩, b,
    ⟨DerivedCategory.Q.mapIso (CochainComplex.mapBifunctorShift₁Iso P Q (curriedTensor _) n) ≪≫
      (DerivedCategory.Q.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso c ≪≫
      ((DerivedCategory.Plus.ι.commShiftIso n).app M).symm⟩⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
/-- The derived tensor product commutes with direct sums. -/
theorem biprod (h : IsTensorProduct K L M) (h' : IsTensorProduct K' L M') :
    IsTensorProduct (K ⊞ K') L (M ⊞ M') := by
  obtain ⟨P, Q, hP, hQ, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  obtain ⟨P', Q', hP', hQ', ⟨a'⟩, ⟨b'⟩, ⟨c'⟩⟩ := h'
  obtain ⟨e⟩ := nonempty_tensorObj_iso₂ (K := P') hQ hP' (Iso.refl _) (b ≪≫ b'.symm)
  exact ⟨P ⊞ P', Q, isKFlat_biprod hP hP', hQ,
    ⟨DerivedCategory.Q.mapBiprod P P' ≪≫ biprod.mapIso a a' ≪≫
      (DerivedCategory.Plus.ι.mapBiprod K K').symm⟩, ⟨b⟩,
    ⟨DerivedCategory.Q.mapIso (tensorObjBiprodIso P P' Q) ≪≫
      DerivedCategory.Q.mapBiprod _ _ ≪≫ biprod.mapIso c (e ≪≫ c') ≪≫
      (DerivedCategory.Plus.ι.mapBiprod M M').symm⟩⟩

end AdicComplex.IsTensorProduct

/-- The tensor product of the constant sheaf with itself is the constant sheaf. -/
theorem AdicComplex.isTensorProduct_constant :
    AdicComplex.IsTensorProduct (constant ℓ X) (constant ℓ X) (constant ℓ X) := by
  have e := ((DerivedCategory.singleFunctorIsoCompQ (AdicSheaf ℓ X) 0).app (𝟙_ _)).symm
  exact ⟨_, _, isKFlat_tensorUnit _, isKFlat_tensorUnit _, ⟨e⟩, ⟨e⟩,
    ⟨DerivedCategory.Q.mapIso (HomologicalComplex.leftUnitor _) ≪≫ e⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis

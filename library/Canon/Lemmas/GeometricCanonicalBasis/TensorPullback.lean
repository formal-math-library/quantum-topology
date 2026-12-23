import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.KFlatResolution
import Canon.Lemmas.GeometricCanonicalBasis.TensorFunctor
import Canon.Lemmas.GeometricCanonicalBasis.TensorProduct

/-!
# Inverse images of derived tensor products

The derived tensor product of complexes that are bounded above commutes with inverse images, and the
constant sheaf is a unit for it.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HomologicalComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive AdicSheaf.pullbackMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- The inverse image of a complex is computed by the inverse images of the terms. -/
noncomputable def pullbackObjIso (f : Y ⟶ X) {K : AdicComplex ℓ X}
    {P : CochainComplex (AdicSheaf ℓ X) ℤ} (e : DerivedCategory.Q.obj P ≅ K.obj) :
    DerivedCategory.Q.obj (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj P) ≅
      ((AdicComplex.pullback ℓ f).obj K).obj :=
  ((AdicSheaf.pullback ℓ f).mapDerivedCategoryFactors.app P).symm ≪≫
    (AdicSheaf.pullback ℓ f).mapDerivedCategory.mapIso e

/-- The inverse image commutes with the derived tensor product of complexes that are bounded
above. -/
theorem AdicComplex.IsTensorProduct.pullback {K L M : AdicComplex ℓ X} (h : K.IsTensorProduct L M)
    (f : Y ⟶ X) (m n : ℤ) [K.obj.IsLE m] [L.obj.IsLE n] :
    ((AdicComplex.pullback ℓ f).obj K).IsTensorProduct ((AdicComplex.pullback ℓ f).obj L)
      ((AdicComplex.pullback ℓ f).obj M) := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, ⟨a₀⟩, ⟨b₀⟩, ⟨c₀⟩⟩ := h
  obtain ⟨P, -, hP, hP', ⟨a⟩⟩ := K.exists_isKFlat m
  obtain ⟨Q, -, hQ, hQ', ⟨b⟩⟩ := L.exists_isKFlat n
  obtain ⟨c⟩ := nonempty_tensorObj_iso₂ hQ hP₀ (a ≪≫ a₀.symm) (b ≪≫ b₀.symm)
  exact ⟨_, _, hP' f, hQ' f, ⟨pullbackObjIso f a⟩, ⟨pullbackObjIso f b⟩,
    ⟨DerivedCategory.Q.mapIso (tensorObjExchange (AdicSheaf.pullback ℓ f) P Q) ≪≫
      pullbackObjIso f (c ≪≫ c₀)⟩⟩

/-- The derived tensor product of the constant sheaf with a complex that is bounded above is this
complex. -/
theorem AdicComplex.isTensorProduct_constant_left (K : AdicComplex ℓ X) (n : ℤ) [K.obj.IsLE n] :
    AdicComplex.IsTensorProduct (AdicComplex.constant ℓ X) K K := by
  obtain ⟨P, -, hP, -, ⟨e⟩⟩ := K.exists_isKFlat n
  exact ⟨_, P, isKFlat_tensorUnit _, hP, ⟨((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm⟩,
    ⟨e⟩, ⟨DerivedCategory.Q.mapIso (HomologicalComplex.leftUnitor P) ≪≫ e⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis

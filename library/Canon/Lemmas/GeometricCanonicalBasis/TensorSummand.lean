import Canon.Lemmas.GeometricCanonicalBasis.KFlatResolution
import Canon.Lemmas.GeometricCanonicalBasis.TensorProduct

/-!
# Derived tensor products with a direct summand

A derived tensor product `M` of `K` and `L` is a direct sum if `K` is one: its summands are derived
tensor products of the summands of `K` with `L`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.monoidalPreadditive AdicSheaf.symmetricCategory

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- A direct summand of a complex that is bounded below is bounded below. -/
theorem exists_iso_of_retract {M : AdicComplex ℓ X} {A : DerivedCategory (AdicSheaf ℓ X)}
    (r : Retract A M.obj) : ∃ N : AdicComplex ℓ X, Nonempty (A ≅ N.obj) := by
  obtain ⟨n, hn⟩ := M.2
  exact ⟨⟨A, n, (DerivedCategory.isGE_iff A n).2 fun i hi => IsZero.of_mono
    (r.map (DerivedCategory.homologyFunctor _ i)).i ((DerivedCategory.isGE_iff M.obj n).1 hn i hi)⟩,
    ⟨Iso.refl _⟩⟩

/-- A direct summand of a complex that is bounded above is bounded above. -/
theorem isLE_of_retract {K L : AdicComplex ℓ X} (r : Retract K L) {n : ℤ} (h : L.IsLE n) :
    K.obj.IsLE n :=
  (DerivedCategory.isLE_iff K.obj n).2 fun i hi => IsZero.of_mono
    (r.map (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor _ i)).i
      ((DerivedCategory.isLE_iff (DerivedCategory.Plus.ι.obj L) n).1 inferInstance i hi)

variable {K K₁ K₂ L M : AdicComplex ℓ X}

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
/-- The derived tensor product of a direct sum with a complex is a direct sum of derived tensor
products. -/
theorem AdicComplex.IsTensorProduct.exists_biprod (h : IsTensorProduct K L M) (e : K ≅ K₁ ⊞ K₂)
    {n : ℤ} (hK : K.IsLE n) :
    ∃ M₁ M₂, IsTensorProduct K₁ L M₁ ∧ Nonempty (M ≅ M₁ ⊞ M₂) := by
  have := isLE_of_retract ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩ hK
  have := isLE_of_retract ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩ hK
  obtain ⟨P, Q, hP, hQ, ⟨a⟩, b, ⟨c⟩⟩ := h
  obtain ⟨P₁, -, h₁, -, ⟨a₁⟩⟩ := AdicComplex.exists_isKFlat K₁ n
  obtain ⟨P₂, -, h₂, -, ⟨a₂⟩⟩ := AdicComplex.exists_isKFlat K₂ n
  obtain ⟨f⟩ := nonempty_tensorObj_iso (K := P₁ ⊞ P₂) hQ (DerivedCategory.Q.mapBiprod P₁ P₂ ≪≫
    biprod.mapIso a₁ a₂ ≪≫ (DerivedCategory.Plus.ι.mapBiprod K₁ K₂).symm ≪≫
      DerivedCategory.Plus.ι.mapIso e.symm ≪≫ a.symm)
  let g := c.symm ≪≫ f.symm ≪≫ DerivedCategory.Q.mapIso (tensorObjBiprodIso P₁ P₂ Q) ≪≫
    DerivedCategory.Q.mapBiprod _ _
  obtain ⟨M₁, ⟨g₁⟩⟩ := exists_iso_of_retract (M := M)
    ⟨biprod.inl ≫ g.inv, g.hom ≫ biprod.fst, by simp⟩
  obtain ⟨M₂, ⟨g₂⟩⟩ := exists_iso_of_retract (M := M)
    ⟨biprod.inr ≫ g.inv, g.hom ≫ biprod.snd, by simp⟩
  exact ⟨M₁, M₂, ⟨P₁, Q, h₁, hQ, ⟨a₁⟩, b, ⟨g₁⟩⟩, ⟨DerivedCategory.Plus.ι.preimageIso (g ≪≫
    biprod.mapIso g₁ g₂ ≪≫ (DerivedCategory.Plus.ι.mapBiprod M₁ M₂).symm)⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis

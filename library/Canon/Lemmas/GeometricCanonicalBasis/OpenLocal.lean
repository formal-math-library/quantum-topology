import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleCover
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# Complexes near the points of a scheme

A complex of sheaves of `ℚ̄_ℓ`-modules is zero if every point has an open neighbourhood on which it
is, and a morphism of complexes is an isomorphism if it is one near every point. A complex on a
noetherian scheme is constructible if it is constructible near every point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- A sheaf is zero if it is zero near every point. -/
theorem isZero_of_forall_exists {F : AdicSheaf ℓ X}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      IsZero ((AdicSheaf.pullback ℓ j).obj F)) : IsZero F := by
  refine isZero_of_forall_subsingleton fun x ↦ ?_
  obtain ⟨U, j, _, hx, hF⟩ := h x
  refine ⟨j.opensRange, hx, fun V f ↦ subsingleton_of_isZero_pullback hF fun v ↦ ?_⟩
  have : f.left ≫ j.opensRange.ι = V.hom := Over.w f.hom
  rw [← this]
  exact (f.left v).2

namespace AdicComplex

/-- A complex is zero if it is zero near every point. -/
theorem isZero_of_forall_exists {K : AdicComplex ℓ X}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      IsZero ((pullback ℓ j).obj K)) : IsZero K := by
  refine (plus_isZero_iff _).2 fun n ↦
    GeometricCanonicalBasis.isZero_of_forall_exists fun x ↦ ?_
  obtain ⟨U, j, hj, hx, hK⟩ := h x
  exact ⟨U, j, hj, hx, ((DerivedCategory.Plus.homologyFunctor _ n).map_isZero hK).of_iso
    ((pullbackHomologyIso ℓ j n).symm.app K)⟩

/-- A morphism of complexes is an isomorphism if it is an isomorphism near every point. -/
theorem isIso_of_forall_exists {K L : AdicComplex ℓ X} (f : K ⟶ L)
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      IsIso ((pullback ℓ j).map f)) : IsIso f := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_forall_exists fun x ↦ ?_)
  obtain ⟨U, j, hj, hx, hf⟩ := h x
  exact ⟨U, j, hj, hx, (Triangle.isZero₃_iff_isIso₁ _
    ((pullback ℓ j).map_distinguished _ hT)).2 hf⟩

/-- A complex on a noetherian scheme is constructible if it is constructible near every point. -/
theorem IsConstructible.of_forall_exists [IsNoetherian X] {K : AdicComplex ℓ X}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      ((AdicComplex.pullback ℓ j).obj K).IsConstructible) : K.IsConstructible := by
  choose U j hj hx hK using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ Set.range (j x)) fun x _ ↦
    (j x).isOpenEmbedding.isOpen_range.mem_nhds (hx x)
  refine isConstructible_complex_of_isImmersion (fun y : t ↦ j y) (fun x ↦ ?_) fun y ↦ hK y
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, h⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

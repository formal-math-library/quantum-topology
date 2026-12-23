import Canon.Lemmas.GeometricCanonicalBasis.OpenBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal

/-!
# Direct images and coverings by two open subschemes

Let `X` be the union of two quasi-compact open subschemes. The direct image of a complex on `X` is
built from the direct images of its restrictions to the two subschemes and to their intersection.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X S U V W : Scheme.{u}} {a : W ⟶ U} {b : W ⟶ V} {i : U ⟶ X}
  {j : V ⟶ X} [IsOpenImmersion i] [QuasiCompact i] [IsOpenImmersion j] [QuasiCompact j]

namespace AdicComplex

omit [QuasiCompact j] in
/-- A complex that vanishes on one of two open subschemes that cover `X` is the direct image of its
restriction to the other one. -/
theorem isIso_unit_of_isZero (sq : IsPullback a b i j)
    (hX : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) {K : AdicComplex ℓ X}
    (hK : IsZero ((pullback ℓ i).obj K)) :
    IsIso ((pullbackPushforwardAdjunction ℓ j).unit.app K) := by
  have h₁ : IsZero ((pullback ℓ a).obj ((pullback ℓ i).obj K)) := (pullback ℓ a).map_isZero hK
  have h₂ : IsZero ((pullback ℓ b).obj ((pullback ℓ j).obj K)) :=
    h₁.of_iso ((pullbackComp' sq.w.symm).symm.app K ≪≫ (pullbackComp' rfl).app K)
  refine isIso_of_forall_exists _ fun x ↦ ?_
  obtain hx | hx := hX x
  · exact ⟨U, i, inferInstance, hx, ⟨0, hK.eq_of_src _ _,
      (isZero_pullback_pushforward_of_isPullback sq.flip h₂).eq_of_src _ _⟩⟩
  · exact ⟨V, j, inferInstance, hx, inferInstance⟩

/-- The direct image of a complex on the union of two open subschemes is built from the direct
images of its restrictions. -/
theorem prop_pushforward_of_cover (sq : IsPullback a b i j) {k : W ⟶ X} (hk : a ≫ i = k)
    (hX : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) (f : X ⟶ S) {P : ObjectProperty (AdicComplex ℓ S)}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {K : AdicComplex ℓ X}
    (hi : P ((pushforward ℓ (i ≫ f)).obj ((pullback ℓ i).obj K)))
    (hj : P ((pushforward ℓ (j ≫ f)).obj ((pullback ℓ j).obj K)))
    (hij : P ((pushforward ℓ (k ≫ f)).obj ((pullback ℓ k).obj K))) :
    P ((pushforward ℓ f).obj K) := by
  obtain ⟨F, u, v, hT⟩ := distinguished_cocone_triangle₁
    ((pullbackPushforwardAdjunction ℓ i).unit.app K)
  refine P.ext_of_isTriangulatedClosed₂ _ ((pushforward ℓ f).map_distinguished _ hT) ?_
    (P.prop_of_iso ((pushforwardComp' rfl).symm.app _) hi)
  have := isIso_unit_of_isZero sq hX (isZero_fibre _ hT)
  have := isIso_baseChange_of_isOpenImmersion sq ((pullback ℓ i).obj K)
  have w : b ≫ j ≫ f = k ≫ f := by rw [← hk, sq.w, Category.assoc]
  let e : (pullback ℓ j).obj ((pushforward ℓ i).obj ((pullback ℓ i).obj K)) ≅
      (pushforward ℓ b).obj ((pullback ℓ k).obj K) :=
    asIso ((baseChange sq.w).app _) ≪≫ (pushforward ℓ b).mapIso ((pullbackComp' hk).symm.app K)
  have h₁ : P ((pushforward ℓ (j ≫ f)).obj
      ((pullback ℓ j).obj ((pushforward ℓ i).obj ((pullback ℓ i).obj K)))) :=
    P.prop_of_iso ((pushforward ℓ (j ≫ f)).mapIso e ≪≫ (pushforwardComp' w).app _).symm hij
  have h₂ := (pushforward ℓ (j ≫ f)).map_distinguished _ ((pullback ℓ j).map_distinguished _ hT)
  have h₃ : P ((pushforward ℓ (j ≫ f)).obj ((pullback ℓ j).obj F)) :=
    P.ext_of_isTriangulatedClosed₁ _ h₂ hj h₁
  exact P.prop_of_iso ((pushforwardComp' (rfl : j ≫ f = _)).symm.app _ ≪≫ (pushforward ℓ f).mapIso
    (asIso ((pullbackPushforwardAdjunction ℓ j).unit.app F)).symm) h₃

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

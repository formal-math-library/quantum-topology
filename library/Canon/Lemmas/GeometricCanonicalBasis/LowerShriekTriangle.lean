import Canon.Lemmas.GeometricCanonicalBasis.IsCompactifiable
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekComp

/-!
# The exact triangle of direct images with compact support

Let `i : Z ⟶ X` be a closed immersion and let `j : U ⟶ X` be the open complement. We show that the
direct image with compact support of a complex on `X` lies in an exact triangle with the direct
images with compact support of its inverse images on `U` and on `Z`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The outer objects of an exact triangle can be replaced by isomorphic objects. -/
theorem exists_mk_mem_distTriang {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {A B : C} (e₁ : T.obj₁ ≅ A) (e₃ : T.obj₃ ≅ B) :
    ∃ (a : A ⟶ T.obj₂) (b : T.obj₂ ⟶ B) (δ : B ⟶ A⟦(1 : ℤ)⟧), Triangle.mk a b δ ∈ distTriang C :=
  ⟨e₁.inv ≫ T.mor₁, T.mor₂ ≫ e₃.hom, e₃.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map e₁.hom,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁.symm (Iso.refl _) e₃.symm
      (Category.comp_id _) (show (T.mor₂ ≫ e₃.hom) ≫ e₃.inv = 𝟙 _ ≫ T.mor₂ by simp)
      (show (e₃.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map e₁.hom) ≫
          (shiftFunctor C (1 : ℤ)).map e₁.inv = e₃.inv ≫ T.mor₃ by
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, e₁.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]))⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Z U S : Scheme.{u}}

/-- The source of a compactifiable morphism is of finite type over `k`. -/
theorem IsCompactifiable.exists_locallyOfFiniteType_source (ℓ : ℕ) [Fact ℓ.Prime] (f : X ⟶ S)
    [h : IsCompactifiable ℓ k f] :
    ∃ s : X ⟶ Spec (.of k), LocallyOfFiniteType s ∧ QuasiCompact s := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨c⟩ := h.nonempty_compactification
  have := c.isGood.isProper
  exact ⟨c.ι ≫ c.π ≫ s, inferInstance, inferInstance⟩

namespace AdicComplex

/-- The direct image with compact support of an extension by zero. -/
theorem nonempty_lowerShriek_extendByZero_iso (j : U ⟶ X) (f : X ⟶ S) [IsOpenImmersion j]
    [QuasiCompact j] [IsCompactifiable ℓ k f] [IsCompactifiable ℓ k (j ≫ f)] {K : AdicComplex ℓ U}
    (hK : K.IsConstructible) : Nonempty ((lowerShriek ℓ k f).obj ((extendByZero ℓ j).obj K) ≅
      (lowerShriek ℓ k (j ≫ f)).obj K) := by
  obtain ⟨s, _, _⟩ := IsCompactifiable.exists_locallyOfFiniteType_source (k := k) ℓ f
  have := IsCompactifiable.of_isImmersion (ℓ := ℓ) j s
  obtain ⟨e⟩ := nonempty_lowerShriek_comp_iso (ℓ := ℓ) (k := k) j f
  obtain ⟨e'⟩ := nonempty_lowerShriek_iso_extendByZero (ℓ := ℓ) (k := k) (f := j)
  exact ⟨(ObjectProperty.ι _).mapIso ((restrictConstructible (lowerShriek ℓ k f)).mapIso
    (e'.symm.app ⟨K, hK⟩) ≪≫ e.symm.app ⟨K, hK⟩)⟩

/-- The direct image with compact support of a direct image along a closed immersion. -/
theorem nonempty_lowerShriek_pushforward_iso (i : Z ⟶ X) (f : X ⟶ S) [IsClosedImmersion i]
    [IsCompactifiable ℓ k f] [IsCompactifiable ℓ k (i ≫ f)] {K : AdicComplex ℓ Z}
    (hK : K.IsConstructible) : Nonempty ((lowerShriek ℓ k f).obj ((pushforward ℓ i).obj K) ≅
      (lowerShriek ℓ k (i ≫ f)).obj K) := by
  obtain ⟨s, _, _⟩ := IsCompactifiable.exists_locallyOfFiniteType_source (k := k) ℓ f
  have := IsCompactifiable.of_isImmersion (ℓ := ℓ) i s
  have hi : IsGood ℓ k i := .of_isClosedImmersion i
  have := hi.keepsConstructible s
  obtain ⟨e⟩ := nonempty_lowerShriek_comp_iso (ℓ := ℓ) (k := k) i f
  obtain ⟨e'⟩ := nonempty_lowerShriek_iso_pushforward hi
  exact ⟨(ObjectProperty.ι _).mapIso ((restrictConstructible (lowerShriek ℓ k f)).mapIso
    (e'.symm.app ⟨K, hK⟩) ≪≫ e.symm.app ⟨K, hK⟩)⟩

variable {i : Z ⟶ X} {j : U ⟶ X} [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact j]
  (h : IsCompl (Set.range i) (Set.range j)) (f : X ⟶ S) [IsCompactifiable ℓ k f]
  [IsCompactifiable ℓ k (j ≫ f)]

include h

/-- The exact triangle of direct images with compact support. -/
theorem exists_triangle_lowerShriek [IsCompactifiable ℓ k (i ≫ f)] {K : AdicComplex ℓ X}
    (hK : K.IsConstructible) :
    ∃ (a : (lowerShriek ℓ k (j ≫ f)).obj ((pullback ℓ j).obj K) ⟶ (lowerShriek ℓ k f).obj K)
      (b : (lowerShriek ℓ k f).obj K ⟶ (lowerShriek ℓ k (i ≫ f)).obj ((pullback ℓ i).obj K))
      (δ : _ ⟶ _), Triangle.mk a b δ ∈ distTriang (AdicComplex ℓ S) := by
  obtain ⟨δ, hT⟩ := exists_triangle_extendByZero h K
  obtain ⟨e₁⟩ := nonempty_lowerShriek_extendByZero_iso (k := k) j f (hK.pullback j)
  obtain ⟨e₂⟩ := nonempty_lowerShriek_pushforward_iso (k := k) i f (hK.pullback i)
  exact exists_mk_mem_distTriang ((lowerShriek ℓ k f).map_distinguished _ hT) e₁ e₂

/-- The unit `K ⟶ i_* i^* K` becomes invertible under the direct image with compact support along
`f` if the direct image with compact support of `K` from the complement vanishes. -/
theorem isIso_lowerShriek_map_unit {K : AdicComplex ℓ X} (hK : K.IsConstructible)
    (h₀ : IsZero ((lowerShriek ℓ k (j ≫ f)).obj ((pullback ℓ j).obj K))) :
    IsIso ((lowerShriek ℓ k f).map ((pullbackPushforwardAdjunction ℓ i).unit.app K)) := by
  obtain ⟨δ, hT⟩ := exists_triangle_extendByZero h K
  obtain ⟨e⟩ := nonempty_lowerShriek_extendByZero_iso (k := k) j f (hK.pullback j)
  exact (Triangle.isZero₁_iff_isIso₂ _ ((lowerShriek ℓ k f).map_distinguished _ hT)).1 (h₀.of_iso e)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

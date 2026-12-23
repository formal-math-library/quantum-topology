import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# Base change for closed immersions

The derived direct image along a closed immersion with quasi-compact open complement commutes with
every base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Mate

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  {L' : A ⥤ A'} {R' : A' ⥤ A} {L : B ⥤ B'} {R : B' ⥤ B} (adj' : L' ⊣ R') (adj : L ⊣ R) {G : A ⥤ B}
  {H : A' ⥤ B'} [G.Full] [G.Faithful] (σ : R' ⋙ G ⟶ H ⋙ R) [IsIso σ]

/-- If `σ : R' ⋙ G ⟶ H ⋙ R` is an isomorphism and `G` is fully faithful, then the mate of `σ` is
universal among the morphisms to values of `H`. -/
theorem bijective_mate_app_comp_map (K : A) (T : A') :
    Function.Bijective fun k : L'.obj K ⟶ T ↦ (mate adj' adj σ).app K ≫ H.map k := by
  have h (k : L'.obj K ⟶ T) : adj.homEquiv _ _ ((mate adj' adj σ).app K ≫ H.map k) =
      G.map (adj'.homEquiv _ _ k) ≫ σ.app T := by
    have h₁ := unit_app_comp_map_mate_app adj' adj σ K
    have h₂ := σ.naturality k
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.comp_map, Category.assoc,
      Functor.comp_obj] at *
    rw [reassoc_of% h₁, h₂]
  rw [← Function.Bijective.of_comp_iff' (adj.homEquiv _ _).bijective]
  refine (congrArg Function.Bijective (funext h)).mpr ?_
  exact (((asIso (σ.app T)).homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective).comp
      (adj'.homEquiv K T).bijective)

/-- Let `σ : R' ⋙ G ⟶ H ⋙ R` be an isomorphism, `G` and `H` fully faithful. The mate of `σ` at `K`
is an isomorphism if its source comes from `H`. -/
theorem isIso_mate_app [H.Full] [H.Faithful] {K : A} {S : A'} (e : L.obj (G.obj K) ≅ H.obj S) :
    IsIso ((mate adj' adj σ).app K) := by
  obtain ⟨m, hm⟩ := H.map_surjective (e.inv ≫ (mate adj' adj σ).app K)
  have : IsIso m := (isIso_iff_coyoneda_map_bijective _).2 fun T ↦ by
    rw [← Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.ofFullyFaithful H).homEquiv.bijective]
    have h (k : L'.obj K ⟶ T) : H.map (m ≫ k) = e.inv ≫ (mate adj' adj σ).app K ≫ H.map k := by
      rw [H.map_comp, hm, Category.assoc]
    refine (congrArg Function.Bijective (funext h)).mpr ?_
    exact e.homFromEquiv.bijective.comp (bijective_mate_app_comp_map adj' adj σ K T)
  have : IsIso (e.inv ≫ (mate adj' adj σ).app K) := hm ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.inv _

end Mate

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z U X' Z' U' : Scheme.{u}}

/-- The image of a base change is the inverse image of the image. -/
theorem range_eq_preimage_of_isPullback {g' : Z' ⟶ Z} {i' : Z' ⟶ X'} {i : Z ⟶ X} {g : X' ⟶ X}
    (sq : IsPullback g' i' i g) : Set.range i' = g ⁻¹' Set.range i := by
  simpa using Scheme.image_preimage_eq_of_isPullback sq Set.univ

variable {g' : Z' ⟶ Z} {i' : Z' ⟶ X'} {i : Z ⟶ X} {g : X' ⟶ X} {g'' : U' ⟶ U} {j' : U' ⟶ X'}
  {j : U ⟶ X}

/-- Base changes of a closed subscheme and its open complement are complementary. -/
theorem isCompl_of_isPullback (sq : IsPullback g' i' i g) (sq' : IsPullback g'' j' j g)
    (h : IsCompl (Set.range i) (Set.range j)) : IsCompl (Set.range i') (Set.range j') := by
  rw [range_eq_preimage_of_isPullback sq, range_eq_preimage_of_isPullback sq']
  exact h.preimage _

namespace AdicComplex

variable [IsClosedImmersion i] (sq : IsPullback g' i' i g)

/-- The direct image from a closed subscheme with quasi-compact complement commutes with base
change. -/
theorem isIso_baseChange_of_isCompl [IsOpenImmersion j] [QuasiCompact j]
    (h : IsCompl (Set.range i) (Set.range j)) (K : AdicComplex ℓ Z) :
    IsIso ((baseChange sq.w).app K) := by
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback sq ‹_›
  have sq' := (IsPullback.of_hasPullback g j).flip
  have h' := isRecollement (ℓ := ℓ) (isCompl_of_isPullback sq sq' h)
  let P := (pullback ℓ g).obj ((pushforward ℓ i).obj K)
  have hP : IsZero ((pullback ℓ (Limits.pullback.fst g j)).obj P) :=
    ((pullback ℓ (Limits.pullback.snd g j)).map_isZero ((isRecollement h).isZero_obj K)).of_iso
      (((pullbackComp' sq'.w.symm).symm ≪≫ pullbackComp' rfl).app _)
  have := h'.isIso_unit_app hP
  rw [baseChange_eq]
  exact isIso_mate_app _ _ _ (asIso ((pullbackPushforwardAdjunction ℓ i').unit.app P))

/-- The direct image along a closed immersion commutes with base change. -/
theorem isIso_baseChange_of_isClosedImmersion [IsLocallyNoetherian X] (K : AdicComplex ℓ Z) :
    IsIso ((baseChange sq.w).app K) := by
  obtain ⟨V, h⟩ := exists_isCompl_range_ι i
  exact isIso_baseChange_of_isCompl sq h K

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis

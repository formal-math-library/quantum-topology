import Canon.Lemmas.GeometricCanonicalBasis.Duality.ProjectiveLine
import Canon.Lemmas.GeometricCanonicalBasis.Duality.UpperShriekOpen

/-!
# The direct image of a projective line

Purity for the zero section `i` of the affine line `r` over `S` is a natural isomorphism
`N⟦-2⟧ ≅ i^! r^* N`. The affine line is an open subscheme of a projective line `f` over `S`. So we
get a natural morphism `N⟦-2⟧ ⟶ f_* f^* N`, a complement of the unit `N ⟶ f_* f^* N`.

## Main result

* `ProjectiveLine.exists_isDirectSum_of_purity`: the complement of the unit of a projective line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Natural transformations that are composed of `ξ : T ⟶ R ⋙ J`, isomorphisms and `κ : J' ⟶ G`. -/
theorem exists_app_eq_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {T : A ⥤ A}
    {R : A ⥤ B} {F : A ⥤ C} {W : C ⥤ B} {J : B ⥤ A} {J' G : C ⥤ A} (ξ : T ⟶ R ⋙ J) (p : R ≅ F ⋙ W)
    (e : W ⋙ J ≅ J') (κ : J' ⟶ G) : ∃ ξ' : T ⟶ F ⋙ G, ∀ N, IsIso (ξ.app N) →
      ∃ a : T.obj N ≅ J'.obj (F.obj N), ξ'.app N = a.hom ≫ κ.app (F.obj N) := by
  refine ⟨ξ ≫ Functor.whiskerRight p.hom J ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft F (e.hom ≫ κ), fun N _ ↦ ⟨asIso (ξ.app N) ≪≫ J.mapIso (p.app N) ≪≫
      e.app (F.obj N), ?_⟩⟩
  simp

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {P S U V : Scheme.{u}} {f : P ⟶ S}

/-- Let `i` be a section of `r : U ⟶ S` and `w : U ⟶ P` an open subscheme over `S`. A natural
isomorphism `T N ≅ i^! r^* N` gives a complement of the unit `N ⟶ f_* f^* N`. -/
theorem exists_isDirectSum_of_section {r : U ⟶ S} {i : S ⟶ U} {w : U ⟶ P} {v : V ⟶ P}
    (hi : i ≫ r = 𝟙 S) (hw : w ≫ f = r) [(pushforward ℓ i).IsLeftAdjoint] [IsOpenImmersion w]
    [QuasiCompact w] [IsClosedImmersion (i ≫ w)] [IsOpenImmersion v] [QuasiCompact v]
    (h : IsCompl (Set.range (i ≫ w)) (Set.range v)) {T : AdicComplex ℓ S ⥤ AdicComplex ℓ S}
    (ξ : T ⟶ pullback ℓ r ⋙ upperShriek ℓ i) :
    ∃ ξ' : T ⟶ pullback ℓ f ⋙ pushforward ℓ f, ∀ N, IsIso (ξ.app N) →
      IsIso ((pullbackPushforwardAdjunction ℓ (v ≫ f)).unit.app N) →
        IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N) (ξ'.app N) := by
  have : (pushforward ℓ (i ≫ w)).IsLeftAdjoint := (isRecollement h).isLeftAdjoint
  have hf : (i ≫ w) ≫ f = 𝟙 S := by rw [Category.assoc, hw, hi]
  obtain ⟨e⟩ := nonempty_upperShriek_iso (ℓ := ℓ) i w
  obtain ⟨ξ', hξ'⟩ := exists_app_eq_comp ξ (pullbackComp' hw) e
    (rightAdjointToSection (upperShriekAdjunction ℓ (i ≫ w))
      ((pushforwardId ℓ).inv ≫ (pushforwardComp' hf).inv))
  refine ⟨ξ', fun N hN hN' ↦ ?_⟩
  obtain ⟨a, ha⟩ := hξ' N hN
  have := AdicComplex.isDirectSum_rightAdjointToSection hf h N
  rw [← (Iso.inv_comp_eq a).2 ha] at this
  exact isDirectSum_of_comp _ a.inv

/-- **The direct image of a projective line**: purity for the zero section of the affine line gives
a complement of the unit. -/
theorem ProjectiveLine.exists_isDirectSum_of_purity (L : ProjectiveLine f)
    [(pushforward ℓ (affinePoint (𝟙 S) 0)).IsLeftAdjoint]
    (ξ : shiftFunctor (AdicComplex ℓ S) (-2 : ℤ) ⟶
      pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S) ⋙ upperShriek ℓ (affinePoint (𝟙 S) 0)) :
    ∃ ξ' : shiftFunctor (AdicComplex ℓ S) (-2 : ℤ) ⟶ pullback ℓ f ⋙ pushforward ℓ f,
      ∀ N, IsIso (ξ.app N) →
        IsIso ((pullbackPushforwardAdjunction ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).unit.app N) →
          IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N) (ξ'.app N) := by
  have : IsClosedImmersion (affinePoint (𝟙 S) 0 ≫ L.w) := L.isClosedImmersion_infty
  have : QuasiCompact L.z := L.quasiCompact_of_isCompl L.infty_comp L.isCompl_range
  have : QuasiCompact L.w := L.symm.quasiCompact_of_isCompl L.symm.infty_comp L.symm.isCompl_range
  have hi : affinePoint (𝟙 S) 0 ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = 𝟙 S := AffineSpace.homOfVector_over _ _
  have h := exists_isDirectSum_of_section hi L.w_comp (v := L.z) L.isCompl_range ξ
  rwa [L.z_comp] at h

end ComparisonTheorems.GeometricCanonicalBasis

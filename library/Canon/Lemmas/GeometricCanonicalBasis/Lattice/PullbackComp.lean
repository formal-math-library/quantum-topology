import Canon.Lemmas.GeometricCanonicalBasis.AdicPullbackSections
import Canon.Lemmas.GeometricCanonicalBasis.LocalLift
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardComp

/-!
# Sections of inverse images along compositions

For morphisms `g : Z ⟶ Y` and `f : Y ⟶ X` of schemes the isomorphism between the inverse image along
`g ≫ f` and the composition of the inverse images is compatible with the images of sections.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The unit of an adjunction whose right adjoint is replaced by an isomorphic functor. -/
theorem ofNatIsoRight_unit_app {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G H : D ⥤ C}
    (adj : F ⊣ G) (iso : G ≅ H) (x : C) :
    (adj.ofNatIsoRight iso).unit.app x = adj.unit.app x ≫ iso.hom.app _ := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (F : AdicSheaf ℓ X)

/-- The inverse image of sections to the inverse image of their domain is the unit of the
adjunction. -/
theorem AdicSheaf.pullbackMap_id {U : X.ProEt} (m : F.val.obj (op U)) : F.pullbackMap f (𝟙 _) m =
    ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F).val.app (op U) m :=
  restrictHom_id _ _

/-- The inverse image of sections along a composition is the inverse image in two steps. -/
theorem AdicSheaf.pullbackComp_pullbackMap_id {U : X.ProEt} (m : F.val.obj (op U)) :
    ((AdicSheaf.pullbackComp ℓ g f).hom.app F).val.app _
      (AdicSheaf.pullbackMap g ((AdicSheaf.pullback ℓ f).obj F)
        ((proEtBaseChangeComp g f).hom.app U) (F.pullbackMap f (𝟙 _) m)) =
      F.pullbackMap (g ≫ f) (𝟙 _) m := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (((AdicSheaf.pullbackPushforwardAdjunction ℓ f).comp
      (AdicSheaf.pullbackPushforwardAdjunction ℓ g)).ofNatIsoRight
        (AdicSheaf.pushforwardComp ℓ g f)) (AdicSheaf.pullbackPushforwardAdjunction ℓ (g ≫ f)) F
  rw [ofNatIsoRight_unit_app, Adjunction.comp_unit_app] at h
  rw [F.pullbackMap_id, F.pullbackMap_id]
  exact congrArg (fun φ : F ⟶ _ ↦ φ.val.app (op U) m) h

/-- The isomorphism `pullbackComp` is compatible with the images of sections. -/
theorem AdicSheaf.pullbackComp_pullbackMap {V : Z.ProEt} {U' : Y.ProEt} {U : X.ProEt}
    (h : V ⟶ (proEtBaseChange g).obj U') (k : U' ⟶ (proEtBaseChange f).obj U)
    (m : F.val.obj (op U)) :
    ((AdicSheaf.pullbackComp ℓ g f).hom.app F).val.app (op V)
      (AdicSheaf.pullbackMap g ((AdicSheaf.pullback ℓ f).obj F) h (F.pullbackMap f k m)) =
        F.pullbackMap (g ≫ f)
          (h ≫ (proEtBaseChange g).map k ≫ (proEtBaseChangeComp g f).inv.app U) m := by
  have h₁ : h ≫ (proEtBaseChange g).map k =
      (h ≫ (proEtBaseChange g).map k ≫ (proEtBaseChangeComp g f).inv.app U) ≫
        (proEtBaseChangeComp g f).hom.app U := by
    simp
  rw [← Category.comp_id k, ← F.restrict_pullbackMap, AdicSheaf.pullbackMap_restrict, h₁,
    ← AdicSheaf.restrict_pullbackMap]
  refine (app_restrict _ _ _).trans ((congrArg _ (F.pullbackComp_pullbackMap_id g f m)).trans ?_)
  exact (F.restrict_pullbackMap (g ≫ f) _ _ m).trans (by simp)

end ComparisonTheorems.GeometricCanonicalBasis

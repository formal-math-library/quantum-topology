import Canon.Lemmas.GeometricCanonicalBasis.BaseChangeShift
import Canon.Lemmas.GeometricCanonicalBasis.Duality.Boundary
import Canon.Lemmas.GeometricCanonicalBasis.Duality.SheafExtension
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Generated

/-!
# Direct images and extensions of the constant sheaf

Let `t : Y ⟶ X` be a morphism. An extension of the constant sheaf on `Y` by itself gives natural
morphisms `K ⟶ K⟦1⟧` for complexes on `Y`, hence morphisms `N ⟶ t_* t^* N⟦1⟧` for complexes on `X`.
If these describe a complement of the unit for the constant sheaf, also after base change, then they
do so for the direct images of constant sheaves.

## Main results

* `constant_distinguished`: the action on the constant sheaf.
* `unitSumLocus_constant`, `unitSumLocus_pushforward`: the decompositions for constant sheaves and
  for direct images.
-/

universe u

open CategoryTheory Category Pretriangulated AlgebraicGeometry MonoidalCategory Functor
  DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.monoidalPreadditive AdicSheaf.pullbackMonoidal

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z T : Scheme.{u}} (S : UnitExtension (AdicSheaf ℓ X))

/-- The action of the inverse image of an extension of the constant sheaf by itself on the constant
sheaf is the connecting morphism of the extension. -/
theorem constant_distinguished (y : Y ⟶ X) :
    Triangle.mk ((pullbackConstantIso ℓ y).inv ≫
        (AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map S.i))
      ((AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map S.p) ≫
        (pullbackConstantIso ℓ y).hom)
      ((unitExtensionPullback S y).selfExtension.actionPlus.app (constant ℓ Y)) ∈
        distTriang (AdicComplex ℓ Y) := by
  let L := AdicSheaf.pullback ℓ y
  let E := (unitExtensionPullback S y).selfExtension
  let T := Plus.singleFunctor (AdicSheaf ℓ Y) 0
  let α := pullbackSingleIso ℓ y 0
  let u : L.obj (𝟙_ _) ≅ 𝟙_ _ := AdicSheaf.pullbackUnitIso ℓ y
  let θ : 𝟙_ (AdicSheaf ℓ Y) ≅ 𝟙_ _ := u.symm ≪≫ (Monoidal.εIso L).symm
  have hi := α.hom.naturality S.i
  have hp := α.hom.naturality S.p
  let e₂ : (AdicComplex.pullback ℓ y).obj ((Plus.singleFunctor _ 0).obj S.obj) ≅
      T.obj (𝟙_ _ ⊗ L.obj S.obj) := α.app S.obj ≪≫ T.mapIso (λ_ _).symm
  refine isomorphic_distinguished _ (E.single_distinguished (𝟙_ _)) _
    (Triangle.isoMk _ _ (T.mapIso θ) e₂ (T.mapIso θ) ?_ ?_ ?_)
  · have h : (λ_ (𝟙_ (AdicSheaf ℓ Y))).inv ≫ 𝟙_ _ ◁ (LaxMonoidal.ε L ≫ L.map S.i) =
        (LaxMonoidal.ε L ≫ L.map S.i) ≫ (λ_ _).inv := (leftUnitor_inv_naturality _).symm
    have h₁ : θ.hom ≫ (ρ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ (LaxMonoidal.ε L ≫ L.map S.i) =
        u.inv ≫ L.map S.i ≫ (λ_ _).inv := by
      rw [← unitors_inv_equal, h, assoc]
      exact (assoc _ _ _).trans (congrArg (u.inv ≫ ·) (Monoidal.η_ε_assoc _ _))
    have h₂ : ((T.map u.inv ≫ α.inv.app _) ≫ (AdicComplex.pullback ℓ y).map
        ((Plus.singleFunctor _ 0).map S.i)) ≫ α.hom.app S.obj ≫ T.map (λ_ _).inv =
          T.map (u.inv ≫ L.map S.i ≫ (λ_ _).inv) := by
      rw [assoc, assoc, T.map_comp, T.map_comp]
      refine congrArg (T.map u.inv ≫ ·) ?_
      refine (congrArg (α.inv.app _ ≫ ·) ((reassoc_of% hi) _)).trans ?_
      exact α.inv_hom_id_app_assoc _ _
    exact h₂.trans ((congrArg T.map h₁.symm).trans (T.map_comp _ _))
  · have h₁ : (λ_ _).inv ≫ 𝟙_ _ ◁ (L.map S.p ≫ OplaxMonoidal.η L) ≫ (ρ_ _).hom =
        L.map S.p ≫ OplaxMonoidal.η L := by
      rw [← unitors_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have h₂ : ((AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map S.p) ≫
        α.hom.app _ ≫ T.map u.hom) ≫ T.map θ.hom =
          α.hom.app S.obj ≫ T.map (L.map S.p ≫ OplaxMonoidal.η L) := by
      rw [assoc, assoc, ← T.map_comp]
      refine ((reassoc_of% hp) _).trans (congrArg (α.hom.app _ ≫ ·) ?_)
      refine Eq.trans ?_ (T.map_comp _ _).symm
      exact congrArg (T.map (L.map S.p) ≫ T.map ·) (u.hom_inv_id_assoc _)
    refine h₂.trans (Eq.trans ?_ (assoc _ _ _).symm)
    exact congrArg (α.hom.app _ ≫ ·) ((congrArg T.map h₁.symm).trans (T.map_comp _ _))
  · exact (E.actionPlus.naturality (T.map θ.hom)).symm

/-- The decomposition of the direct image for the constant sheaf. -/
theorem unitSumLocus_constant (y : Y ⟶ X) (t : Y ⟶ Z)
    (h : ∀ c : constant ℓ Y ⟶ (constant ℓ Y)⟦(1 : ℤ)⟧,
      Triangle.mk ((pullbackConstantIso ℓ y).inv ≫
          (AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map S.i))
        ((AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map S.p) ≫
          (pullbackConstantIso ℓ y).hom) c ∈ distTriang (AdicComplex ℓ Y) →
      IsDirectSum ((constantUnit ℓ t)⟦(1 : ℤ)⟧' ) (constantUnit ℓ t ≫
        (pushforward ℓ t).map c ≫ ((pushforward ℓ t).commShiftIso (1 : ℤ)).hom.app _)) :
    unitSumLocus (unitExtensionPullback S y).selfExtension.actionPlus
      (pullbackPushforwardAdjunction ℓ t) (constant ℓ Z) := by
  refine (isDirectSum_shiftedHom_iff _ (𝟙 (pushforward ℓ t)) (pullbackConstantIso ℓ t).hom
    (η' := constantUnit ℓ t) ?_).2 (h _ (constant_distinguished S y))
  rw [NatTrans.id_app, id_comp]
  exact (Adjunction.homEquiv_unit _ _ _ _).symm

/-- The decomposition of the direct image for direct images. -/
theorem unitSumLocus_pushforward {h : T ⟶ Z} {t : X ⟶ Z} {t' : Y ⟶ T} {h' : Y ⟶ X}
    (w : t' ≫ h = h' ≫ t) {N : AdicComplex ℓ T} (hw : IsIso ((baseChange w).app N))
    (hN : unitSumLocus (unitExtensionPullback S h').selfExtension.actionPlus
      (pullbackPushforwardAdjunction ℓ t') N) :
    unitSumLocus S.selfExtension.actionPlus (pullbackPushforwardAdjunction ℓ t)
      ((pushforward ℓ h).obj N) := by
  rw [baseChange_eq] at hw
  exact unitSumLocus_map _ _ _ _ (pushforwardSquareIso w).hom (map_actionPlus_app_pullback S h') hN

end ComparisonTheorems.GeometricCanonicalBasis

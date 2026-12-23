import Canon.Lemmas.GeometricCanonicalBasis.OverInjective
import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.Lemmas.GeometricCanonicalBasis.Restriction
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Restrictions of injective sheaves

Let `h : V ⟶ X` be a weakly étale morphism. The inverse image of an injective sheaf of
`ℚ̄_ℓ`-modules along `h` is injective.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {V X : Scheme.{u}} (h : V ⟶ X) [WeaklyEtale h]

/-- Restriction along the identity changes nothing. -/
theorem congr_map_id {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat} (M : PresheafOfModules R)
    {X : Cᵒᵖ} (x : M.obj X) : M.map (𝟙 X) x = x := by
  rw [M.map_id]
  rfl

/-- An injective sheaf of modules is injective as a presheaf of modules. -/
theorem injective_val (I : AdicSheaf ℓ X) [Injective I] : Injective I.val :=
  Injective.injective_of_adjoint (PresheafOfModules.sheafificationAdjunction (𝟙 _)) I

/-- An object of the pro-étale site of `V` as an object over `V` of the pro-étale site of `X`. -/
def proEtToOver : V.ProEt ⥤ Over (Scheme.ProEt.mk h) where
  obj U := Over.mk (Y := (proEtMap h).obj U) (MorphismProperty.Over.homMk U.hom rfl trivial)
  map f := Over.homMk ((proEtMap h).map f) (proEt_hom_ext (Over.w f.hom))

set_option backward.isDefEq.respectTransparency false in
/-- An object over `V` of the pro-étale site of `X` as an object of the pro-étale site of `V`. -/
def overToProEt : Over (Scheme.ProEt.mk h) ⥤ V.ProEt where
  obj U := Scheme.ProEt.mk (S := V) (X := U.left.left) U.hom.left
  map {U U'} g := MorphismProperty.Over.homMk g.left.left
    (congrArg (fun f : U.left ⟶ Scheme.ProEt.mk h ↦ f.left) (Over.w g)) trivial

set_option backward.isDefEq.respectTransparency false in
/-- An object over `V` of the pro-étale site of `X`, seen as a scheme over `V` and then over `X`
again. -/
def overHom (U : Over (Scheme.ProEt.mk h)) :
    U.left ⟶ (proEtMap h).obj ((overToProEt h).obj U) :=
  MorphismProperty.Over.homMk (𝟙 U.left.left) ((Category.id_comp _).trans (Over.w U.hom.hom))
    trivial

/-- The morphisms `overHom` are natural. -/
theorem overHom_naturality {U U' : Over (Scheme.ProEt.mk h)} (g : U ⟶ U') :
    g.left ≫ overHom h U' = overHom h U ≫ (proEtMap h).map ((overToProEt h).map g) :=
  proEt_hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

section

variable {h} {I : AdicSheaf ℓ X} {A' B' : AdicSheaf ℓ V}

variable (h) in
/-- A sheaf on `V` as a presheaf on the objects over `V`. -/
def overPresheaf (M : AdicSheaf ℓ V) : PresheafOfModules.{u + 1}
    ((Over.forget (Scheme.ProEt.mk h)).op ⋙ (coefficientSheaf ℓ X).obj) :=
  (PresheafOfModules.pushforward₀ (overToProEt h) (coefficientSheaf ℓ V).obj).obj M.val

/-- A morphism to the restriction of a sheaf as a morphism of presheaves on the objects over `V`. -/
def overPresheafHom (φ : A' ⟶ (AdicSheaf.restriction ℓ h).obj I) : overPresheaf h A' ⟶
    (PresheafOfModules.pushforward₀ (Over.forget _) (coefficientSheaf ℓ X).obj).obj I.val :=
  PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom ((I.val.restrictₛₗ (overHom h U.unop).op).toAddMonoidHom.comp
        (φ.val.app (op ((overToProEt h).obj U.unop))).hom.toAddMonoidHom)
      naturality U U' g := by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
        have h₁ := PresheafOfModules.naturality_apply φ.val ((overToProEt h).map g.unop).op x
        refine (congrArg (I.val.map (overHom h U'.unop).op) h₁).trans ?_
        refine (I.val.map_comp_apply ((proEtMap h).map ((overToProEt h).map g.unop)).op
          (overHom h U'.unop).op _).symm.trans ?_
        refine (I.val.congr_map_apply (congrArg Quiver.Hom.op
          (overHom_naturality h g.unop).symm) _).trans ?_
        exact I.val.map_comp_apply (overHom h U.unop).op g.unop.left.op _ }
    fun U r x ↦ by
      refine (congrArg (I.val.map (overHom h U.unop).op)
        ((φ.val.app (op ((overToProEt h).obj U.unop))).hom.map_smul r x)).trans ?_
      exact I.val.map_smul (overHom h U.unop).op r _

/-- A morphism of presheaves on the objects over `V` as a morphism of sheaves on `V`. -/
def ofOverPresheafHom (ψ : overPresheaf h B' ⟶
    (PresheafOfModules.pushforward₀ (Over.forget _) (coefficientSheaf ℓ X).obj).obj I.val) :
    B' ⟶ (AdicSheaf.restriction ℓ h).obj I :=
  ⟨PresheafOfModules.homMk
    { app T := AddCommGrpCat.ofHom
        (ψ.app (op ((proEtToOver h).obj T.unop))).hom.toAddMonoidHom
      naturality T T' g := by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
        exact PresheafOfModules.naturality_apply ψ ((proEtToOver h).map g.unop).op x }
    fun T r x ↦ (ψ.app (op ((proEtToOver h).obj T.unop))).hom.map_smul r x⟩

/-- The restriction of an injective sheaf along a weakly étale morphism is injective. -/
instance [Injective I] : Injective ((AdicSheaf.restriction ℓ h).obj I) where
  factors {A' B'} φ i _ := by
    have := injective_val I
    have : Mono i.val := (SheafOfModules.forget _).map_mono i
    let i' : overPresheaf h A' ⟶ overPresheaf h B' :=
      (PresheafOfModules.pushforward₀ (overToProEt h) (coefficientSheaf ℓ V).obj).map i.val
    have : Mono i' := PresheafOfModules.mono_of_injective fun U ↦
      PresheafOfModules.injective_of_mono i.val _
    have : Injective ((PresheafOfModules.pushforward₀ (Over.forget (Scheme.ProEt.mk h))
      (coefficientSheaf ℓ X).obj).obj I.val) := injective_pushforward₀_forget.{u + 1}
    refine ⟨ofOverPresheafHom (Injective.factorThru (overPresheafHom φ) i'), ?_⟩
    have hψ := Injective.comp_factorThru (overPresheafHom φ) i'
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun T ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    have h₁ := congr(($hψ).app (op ((proEtToOver h).obj T.unop)) x)
    have h₂ : (overHom h ((proEtToOver h).obj T.unop)).op = 𝟙 (op ((proEtMap h).obj T.unop)) := rfl
    exact h₁.trans ((I.val.congr_map_apply h₂ _).trans (congr_map_id _ _))

end

instance : (AdicSheaf.pullback ℓ h).PreservesInjectiveObjects where
  injective_obj {I} _ := Injective.of_iso ((restrictionIsoPullback ℓ h).app I) inferInstance

end ComparisonTheorems.GeometricCanonicalBasis

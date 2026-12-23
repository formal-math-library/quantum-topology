/-
Categories of module transformations out of a module with a free retraction.
-/
import Canon.HigherFusion.FusionTwo.EndAssociatorNat
import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FreeRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategoryAdditive
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Intertwining

/-!
# Hom categories through a free retraction

Restriction along the free module 2-functor makes every category of module transformations out of
a module with a free retraction a natural retract of one out of the regular module.

* `HigherFusion.ModuleTwoFunctor.preFunctor`: restriction along a module 2-functor.
* `HigherFusion.Reduction.FreeRetraction.isFiniteSemisimple_hom`: the categories of module
  transformations are finite semisimple.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

namespace ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- Restriction along a module 2-functor, as a functor of module transformations. -/
def preFunctor (E : ModuleTwoFunctor A B) (G G' : ModuleTwoFunctor B D) :
    (G ⟶ G') ⥤ (E.comp G ⟶ E.comp G') where
  obj φ := preTransformation E φ
  map Δ := preModification E Δ
  map_id _ := modification_ext fun _ => rfl
  map_comp _ _ := modification_ext fun _ => rfl

/-- Images of module modifications compose. -/
theorem postModification_comp {F F' : ModuleTwoFunctor A B} {θ θ' θ'' : F ⟶ F'} (Γ : θ ⟶ θ')
    (Δ : θ' ⟶ θ'') (G : ModuleTwoFunctor B D) :
    postModification (Γ ≫ Δ) G = postModification Γ G ≫ postModification Δ G :=
  modification_ext fun m => G.map₂_comp (Γ.1.as.app m) (Δ.1.as.app m)

/-- The image of an identity module modification. -/
theorem postModification_id {F F' : ModuleTwoFunctor A B} (θ : F ⟶ F')
    (G : ModuleTwoFunctor B D) : postModification (𝟙 θ) G = 𝟙 _ :=
  modification_ext fun m => G.map₂_id (θ.trans.app m)

/-- The identity is the composite of `(EF)G → E(FG)` and its opposite. -/
def assocTransformationUnitIso (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    (G : ModuleTwoFunctor D R) : 𝟙 ((E.comp F).comp G) ≅
      (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
        assocTransformationInv E F G :=
  isoMk (assocTransUnit E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, id_comparison]
    exact ChangeComparison.core_cancel (assocχIso E F G c m) (R.actIdIso c _) _
      (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
      (R.toActionData.mergeRight_id_left c _)
      (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

/-- The associativity transformations intertwine restriction along a composite with restriction
twice. -/
def assocIntertwine (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    (G G' : ModuleTwoFunctor D R) :
    (preFunctor F G G' ⋙ preFunctor E (F.comp G) (F.comp G')) ⋙
        precomp (E.comp (F.comp G'))
          (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≅
      preFunctor (E.comp F) G G' ⋙
        postcomp ((E.comp F).comp G)
          (assocTransformation E F G' : (E.comp F).comp G' ⟶ E.comp (F.comp G')) :=
  NatIso.ofComponents (fun φ => (prePreIso E F φ).symm) fun {φ ψ} Δ => modification_ext fun m => by
    change 𝟙 _ ◁ Δ.1.as.app (F.obj (E.obj m)) ≫ (λ_ _).hom ≫ (ρ_ _).inv =
      ((λ_ _).hom ≫ (ρ_ _).inv) ≫ Δ.1.as.app (F.obj (E.obj m)) ▷ 𝟙 _
    simp

/-- The interchange intertwines the restrictions along the two ends of a transformation. -/
def interchangeIntertwine {E E' : ModuleTwoFunctor A B} (s : E ⟶ E')
    (G G' : ModuleTwoFunctor B D) :
    preFunctor E' G G' ⋙ precomp (E'.comp G') (postTransformation s G) ≅
      preFunctor E G G' ⋙ postcomp (E.comp G) (postTransformation s G') :=
  NatIso.ofComponents (fun φ => interchangeIso s φ) fun Δ => modification_ext fun m =>
    Δ.1.as.naturality (s.trans.app m)

/-- The unit transformations intertwine restriction along the identity with the identity. -/
def leftUnitIntertwine (G G' : ModuleTwoFunctor A B) :
    preFunctor (ModuleTwoFunctor.id A) G G' ⋙
        postcomp ((ModuleTwoFunctor.id A).comp G)
          (leftUnitTransformation G' : (ModuleTwoFunctor.id A).comp G' ⟶ G') ≅
      𝟭 (G ⟶ G') ⋙
        precomp G' (leftUnitTransformation G : (ModuleTwoFunctor.id A).comp G ⟶ G) :=
  NatIso.ofComponents (fun φ => isoMk (leftUnitTransNatural φ.trans) (leftUnitNat_mem φ))
    fun {φ ψ} Δ => modification_ext fun m => by
      change Δ.1.as.app m ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv =
        ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ Δ.1.as.app m
      simp

end ModuleTwoFunctor

namespace Reduction.FreeRetraction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (R : FreeRetraction k A)
  (F G : ModuleTwoFunctor A B)

/-- The unit transformation as a 1-morphism. -/
abbrev unitTo : (ModuleTwoFunctor.id A).comp F ⟶ F := leftUnitTransformation F

/-- Its inverse as a 1-morphism. -/
abbrev unitFrom : F ⟶ (ModuleTwoFunctor.id A).comp F := leftUnitTransformationInv F

/-- The associativity transformation as a 1-morphism. -/
abbrev assocTo : (R.forget.comp R.free).comp F ⟶ R.forget.comp (R.free.comp F) :=
  assocTransformation R.forget R.free F

/-- Its inverse as a 1-morphism. -/
abbrev assocFrom : R.forget.comp (R.free.comp F) ⟶ (R.forget.comp R.free).comp F :=
  assocTransformationInv R.forget R.free F

/-- The 1-morphism `F ⟶ forget (free F)`. -/
def sectTo : F ⟶ R.forget.comp (R.free.comp F) :=
  unitFrom F ≫ postTransformation R.sect F ≫ R.assocTo F

/-- The 1-morphism `forget (free F) ⟶ F`. -/
def retrFrom : R.forget.comp (R.free.comp F) ⟶ F :=
  R.assocFrom F ≫ postTransformation R.retr F ≫ unitTo F

/-- Restriction twice is intertwined with the identity. -/
def intertwine :
    (preFunctor R.free F G ⋙ preFunctor R.forget (R.free.comp F) (R.free.comp G)) ⋙
        precomp (R.forget.comp (R.free.comp G)) (R.sectTo F) ≅
      𝟭 (F ⟶ G) ⋙ postcomp F (R.sectTo G) :=
  intertwineComp
    (intertwineComp (assocIntertwine R.forget R.free F G) (interchangeIntertwine R.sect F G))
    (intertwineInv (leftUnitIntertwine F G) (leftUnitCounitIso F) (leftUnitUnitIso G))

/-- The composite of the two 1-morphisms reduces to the image of `sect ≫ retr`. -/
def sectToRetrFrom : R.sectTo G ≫ R.retrFrom G ≅
    unitFrom G ≫ postTransformation (R.sect ≫ R.retr) G ≫ unitTo G :=
  α_ (unitFrom G) (postTransformation R.sect G ≫ R.assocTo G) (R.retrFrom G) ≪≫
    whiskerLeftIso (unitFrom G) (α_ (postTransformation R.sect G) (R.assocTo G) (R.retrFrom G) ≪≫
      whiskerLeftIso (postTransformation R.sect G)
        ((α_ (R.assocTo G) (R.assocFrom G) (postTransformation R.retr G ≫ unitTo G)).symm ≪≫
          whiskerRightIso (assocTransformationUnitIso R.forget R.free G).symm
            (postTransformation R.retr G ≫ unitTo G) ≪≫
          λ_ (postTransformation R.retr G ≫ unitTo G)) ≪≫
      (α_ (postTransformation R.sect G) (postTransformation R.retr G) (unitTo G)).symm ≪≫
      whiskerRightIso (postWhiskerCompIso R.sect R.retr G).symm (unitTo G))

/-- The image of the identity between the unit transformations is the identity. -/
def unitIso : 𝟙 G ≅
    unitFrom G ≫ postTransformation (𝟙 (ModuleTwoFunctor.id A)) G ≫ unitTo G :=
  leftUnitCounitIso G ≪≫ whiskerLeftIso (unitFrom G) ((λ_ (unitTo G)).symm ≪≫
    whiskerRightIso (postWhiskerIdIso (ModuleTwoFunctor.id A) G).symm (unitTo G))

/-- The identity into the composite of the two 1-morphisms. -/
def unitIncl : 𝟙 G ⟶ R.sectTo G ≫ R.retrFrom G :=
  (unitIso G).hom ≫ unitFrom G ◁ (postModification R.incl G ▷ unitTo G) ≫
    (R.sectToRetrFrom G).inv

/-- The composite of the two 1-morphisms onto the identity. -/
def unitProj : R.sectTo G ≫ R.retrFrom G ⟶ 𝟙 G :=
  (R.sectToRetrFrom G).hom ≫ unitFrom G ◁ (postModification R.proj G ▷ unitTo G) ≫
    (unitIso G).inv

/-- The two split. -/
theorem unitIncl_unitProj : R.unitIncl G ≫ R.unitProj G = 𝟙 _ := by
  simp only [unitIncl, unitProj, Category.assoc, Iso.inv_hom_id_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, ← postModification_comp,
    R.incl_proj, postModification_id]
  simp

variable [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
  [B.IsLinear k]

include R in
/-- **The categories of module transformations out of a module with a free retraction into a
linear module with finite semisimple categories of 1-morphisms are finite semisimple.** -/
theorem isFiniteSemisimple_hom (h : ∀ a b : N, Linear.IsFiniteSemisimple k (a ⟶ b)) :
    letI := homPreadditive k A B F G
    letI := homLinear k A B F G
    Linear.IsFiniteSemisimple k (F ⟶ G) := by
  let := fun F G : ModuleTwoFunctor A B => homPreadditive k A B F G
  let := fun F G : ModuleTwoFunctor A B => homLinear k A B F G
  let := homPreadditive k (ModuleTwoCategory.regular MC) B (R.free.comp F) (R.free.comp G)
  let := homLinear k (ModuleTwoCategory.regular MC) B (R.free.comp F) (R.free.comp G)
  have : ∀ a b : N, IsIdempotentComplete (a ⟶ b) := fun a b => have := (h a b).1; inferInstance
  have : ∀ a b : N, HasFiniteBiproducts (a ⟶ b) := fun a b => have := (h a b).1; inferInstance
  have := isIdempotentComplete_hom k F G
  have := hasFiniteBiproducts_hom k F G
  have : (preFunctor R.free F G).Additive := { map_add := modification_ext fun _ => rfl }
  have : (preFunctor R.free F G).Linear k := { map_smul := fun _ _ => modification_ext fun _ => rfl }
  let Ψ₀ := preFunctor R.forget (R.free.comp F) (R.free.comp G)
  let X := precomp (R.forget.comp (R.free.comp G)) (R.sectTo F)
  let Y := postcomp F (R.retrFrom G)
  let Ψ := (Ψ₀ ⋙ X) ⋙ Y
  let e : ((preFunctor R.free F G ⋙ Ψ₀) ⋙ X) ⋙ Y ≅ preFunctor R.free F G ⋙ Ψ :=
    Functor.isoWhiskerRight (Functor.associator _ Ψ₀ X) Y ≪≫ Functor.associator _ (Ψ₀ ⋙ X) Y
  have hadd {a b c d : N} (x : a ⟶ b) (y : c ⟶ d) {p q : b ⟶ c} (f g : p ⟶ q) :
      (x ◁ (f + g)) ▷ y = (x ◁ f) ▷ y + (x ◁ g) ▷ y := by
    rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)]
  have : Ψ.Additive := { map_add := modification_ext fun m => hadd _ _ _ _ }
  exact Linear.IsFiniteSemisimple.of_naturalRetract (preFunctor R.free F G) Ψ
    (retractIncl (R.intertwine F G) (R.unitIncl G) ≫ e.hom)
    (e.inv ≫ retractProj (R.intertwine F G) (R.unitProj G))
    ((Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc e _)).trans
      (retractIncl_retractProj _ _ _ (R.unitIncl_unitProj G))))
    (isFiniteSemisimple_hom_regular k h _ _)

end Reduction.FreeRetraction

end HigherFusion

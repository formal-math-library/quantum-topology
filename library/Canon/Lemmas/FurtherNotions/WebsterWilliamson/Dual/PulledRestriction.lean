import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SheafTensor

/-!
# Restrictions to the inverse image of an object of a site, extended by zero

Let `s` be a functor between sites. For an object `X` of the target, sheaves on the source have a
tensor product with the linear combinations of the maps from the objects `s Y` to `X`. If `s` is
continuous and cocontinuous, then the inverse image along `s` takes the restriction to `X`, extended
by zero, to this tensor product.

## Main definitions

* `WebsterWilliamson.pulledRestriction J R s X`: the tensor product.
* `WebsterWilliamson.pulledRestrictionIso`: the inverse image of the restriction to `X`.
-/

open CategoryTheory MonoidalCategory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  (J : GrothendieckTopology C) (R : Type) [CommRing R] (s : C ⥤ D)

/-- The tensor product of sheaves with the linear combinations of the maps from the objects `s Y` to
an object `X`. -/
def pulledRestriction : D ⥤ Sheaf J (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙
    (Functor.whiskeringLeft _ _ _).obj s.op) ⋙ sheafTensor J R

variable (X : D)

instance : ((pulledRestriction J R s).obj X).Additive :=
  inferInstanceAs ((sheafTensor J R).obj (s.op ⋙ yoneda.obj X ⋙ ModuleCat.free R)).Additive

instance : PreservesFiniteLimits ((pulledRestriction J R s).obj X) :=
  have (Y : Cᵒᵖ) : Module.Flat R ((s.op ⋙ yoneda.obj X ⋙ ModuleCat.free R).obj Y) :=
    inferInstanceAs (Module.Flat R (_ →₀ R))
  inferInstanceAs (PreservesFiniteLimits
    ((sheafTensor J R).obj (s.op ⋙ yoneda.obj X ⋙ ModuleCat.free R)))

instance : PreservesFiniteColimits ((pulledRestriction J R s).obj X) :=
  inferInstanceAs (PreservesFiniteColimits
    ((sheafTensor J R).obj (s.op ⋙ yoneda.obj X ⋙ ModuleCat.free R)))

variable {J s} [EssentiallySmall.{0} D] {K : GrothendieckTopology D} [s.IsContinuous J K]
  [s.IsCocontinuous J K]

/-- The inverse image of the restriction to an object, extended by zero. -/
def pulledRestrictionIso :
    s.sheafPushforwardContinuous (ModuleCat.{0} R) J K ⋙ (pulledRestriction J R s).obj X ≅
      (extendedRestriction K R).obj X ⋙ s.sheafPushforwardContinuous _ J K :=
  pulledTensorIso J K s (yoneda.obj X ⋙ ModuleCat.free R)

theorem pulledRestrictionIso_naturality {X Y : D} (f : X ⟶ Y) :
    Functor.whiskerLeft (s.sheafPushforwardContinuous (ModuleCat.{0} R) J K)
        ((pulledRestriction J R s).map f) ≫ (pulledRestrictionIso R Y).hom =
      (pulledRestrictionIso R X).hom ≫ Functor.whiskerRight ((extendedRestriction K R).map f)
        (s.sheafPushforwardContinuous _ J K) :=
  NatTrans.ext (funext fun M ↦
    (s.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) J K).hom.naturality
      ((Functor.whiskerRight (yoneda.map f) (ModuleCat.free R)) ▷ M.obj))

end WebsterWilliamson

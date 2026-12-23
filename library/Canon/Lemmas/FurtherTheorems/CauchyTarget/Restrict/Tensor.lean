/-
The tensor product of finite semisimple categories that a tensor product of Cauchy complete linear
categories gives.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Cells
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Components

/-!
# The restricted tensor product

A homomorphism `T : TwoVect k × TwoVect k ⥤ᵖ TwoVect k` under which the finite semisimple categories
are closed restricts to `FinSemisimpleLinCat k`.

## Main definitions

* `IsClosedUnder T`: the value of `T` at two finite semisimple categories is one.
* `resTensor hT`: the restriction of `T`.
-/

universe u

open CategoryTheory Bicategory Limits HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

noncomputable section

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k]

/-- Two linear functors as a 1-morphism of the square of `TwoVect k`. -/
abbrev inclPair {X Y : SemisimpleLinCat k × SemisimpleLinCat k} (f : X ⟶ Y) :
    (incl X.1, incl X.2) ⟶ (incl Y.1, incl Y.2) :=
  inclHom f.1 ×ₘ inclHom f.2

/-- Two natural transformations as a 2-morphism of the square of `TwoVect k`. -/
abbrev inclPairCell {X Y : SemisimpleLinCat k × SemisimpleLinCat k} {f g : X ⟶ Y} (η : f ⟶ g) :
    inclPair f ⟶ inclPair g :=
  inclCell η.1 ×ₘ inclCell η.2

variable (T : TwoVect.{u, u, u + 1} k × TwoVect.{u, u, u + 1} k ⥤ᵖ TwoVect.{u, u, u + 1} k)

/-- The finite semisimple categories are closed under the tensor product `T`. -/
def IsClosedUnder : Prop :=
  ∀ C D : SemisimpleLinCat k, IsFiniteSemisimpleCategory (Ob (T.obj (incl C, incl D))) k

variable {T} (hT : IsClosedUnder T)

/-- The tensor product of finite semisimple categories. -/
def resTensor : SemisimpleLinCat k × SemisimpleLinCat k ⥤ᵖ SemisimpleLinCat k where
  obj X := res (T.obj (incl X.1, incl X.2)) (hT X.1 X.2)
  map f := resHom (T.map (inclPair f))
  map₂ η := resCell (T.map₂ (inclPairCell η))
  map₂_id f := inclCell_injective (T.map₂_id (inclPair f))
  map₂_comp η θ := inclCell_injective (T.map₂_comp (inclPairCell η) (inclPairCell θ))
  mapId X := resIso (T.mapId (incl X.1, incl X.2))
  mapComp f g := resIso (T.mapComp (inclPair f) (inclPair g))
  map₂_whisker_left f _ _ η :=
    inclCell_injective (T.map₂_whisker_left (inclPair f) (inclPairCell η))
  map₂_whisker_right η h :=
    inclCell_injective (T.map₂_whisker_right (inclPairCell η) (inclPair h))
  map₂_associator f g h :=
    inclCell_injective (T.map₂_associator (inclPair f) (inclPair g) (inclPair h))
  map₂_left_unitor f := inclCell_injective (T.map₂_left_unitor (inclPair f))
  map₂_right_unitor f := inclCell_injective (T.map₂_right_unitor (inclPair f))

/-- The restricted tensor product of two objects is that of `T`. -/
theorem incl_resTensor (C D : SemisimpleLinCat k) :
    incl ((resTensor hT).obj (C, D)) = T.obj (incl C, incl D) := rfl

/-- The restricted tensor product of two 1-morphisms is that of `T`. -/
theorem inclHom_resTensor {C C' D D' : SemisimpleLinCat k} (F : C ⟶ C') (G : D ⟶ D') :
    inclHom ((resTensor hT).map (F ×ₘ G)) = T.map (inclHom F ×ₘ inclHom G) := rfl

/-- The restricted tensor product has the values of `T`. -/
theorem resTensor_rules :
    (∀ C D : SemisimpleLinCat k, incl ((resTensor hT).obj (C, D)) = T.obj (incl C, incl D)) ∧
    (∀ {C C' D D' : SemisimpleLinCat k} (F : C ⟶ C') (G : D ⟶ D'),
      TotalHom.mk (inclHom ((resTensor hT).map (F ×ₘ G))) = .tensor T ⟨inclHom F⟩ ⟨inclHom G⟩) ∧
    (∀ {C C' D D' : SemisimpleLinCat k} {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G'),
      TotalCell.mk (inclCell (tensorCell (resTensor hT) η θ)) =
        .tensor T ⟨inclCell η⟩ ⟨inclCell θ⟩) ∧
    (∀ C D : SemisimpleLinCat k,
      TotalIso.mk (inclIso ((resTensor hT).mapId (C, D))) = .tensorId T (incl C) (incl D)) ∧
    ∀ {C C' C'' D D' D'' : SemisimpleLinCat k} (F : C ⟶ C') (G : D ⟶ D') (F' : C' ⟶ C'')
      (G' : D' ⟶ D''), TotalIso.mk (inclIso ((resTensor hT).mapComp (F ×ₘ G) (F' ×ₘ G'))) =
        .tensorComp T ⟨inclHom F⟩ ⟨inclHom G⟩ ⟨inclHom F'⟩ ⟨inclHom G'⟩ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun F G F' G' =>
    (tensor_mk_rules T).2.2.2 (inclHom F) (inclHom G) (inclHom F') (inclHom G')⟩

end FurtherTheorems.CauchyTarget

import Canon.Lemmas.FurtherNotions.GrayMonoidal.StrictTensorHom

/-!
# The monoidal homomorphism of a pseudofunctor that preserves strict tensor products

A pseudofunctor that preserves strict tensor products and their units up to equality is a monoidal
homomorphism: both sides of the axioms (HTA1) and (HTA2) are canonical 2-morphisms, hence equal.

## Main definitions

* `CategoryTheory.Bicategory.StrictTensorHom.monoidalHomomorphism`: the monoidal homomorphism.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace MonoidalCompanions

variable {B : Type u} [Bicategory.{w, v} B] {K : TensorCompanions.{t, s} B}
  (M : MonoidalCompanions K)

/-- A component of the inverse of the right unitor is marked. -/
instance markedRInvApp (a : B) : K.toCompanions.Marked (M.tensorUnit.rInvApp a) :=
  ⟨M.right.inv.app a, Iso.refl _⟩

/-- The unit of the right unitor is canonical. -/
instance isCanonical_rUnitIso (a : B) :
    K.toCompanions.IsCanonical (M.tensorUnit.rUnitIso a).hom :=
  Companions.isCanonical_cancelIso (M.right.hom_inv_app a)

/-- The counit of the right unitor is canonical. -/
instance isCanonical_rCounitIso (a : B) :
    K.toCompanions.IsCanonical (M.tensorUnit.rCounitIso a).hom :=
  Companions.isCanonical_cancelIso (M.right.inv_hom_app a)

end MonoidalCompanions

namespace StrictTensorHom

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {S : StrictTensor B} {S' : StrictTensor B'} (H : StrictTensorHom S S')

open TensorComparison

/-- The associativity cell is canonical. -/
instance isCanonical_ωFig (a b c : B) : S'.companions.toCompanions.IsCanonical
    (ωFig (S := S.monoidalCompanions.tensorAssociator)
      (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom H.ω a b c).hom :=
  @Companions.isCanonical_inv _ _ S'.companions.toCompanions _ _ _ _ _ _ _ (H.isCanonical_ω a b c)

/-- The left unit cell is canonical. -/
instance isCanonical_γFig (a : B) : S'.companions.toCompanions.IsCanonical
    (γFig (S := S.monoidalCompanions.tensorAssociator)
      (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
      (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom H.γ a).hom :=
  @Companions.isCanonical_inv _ _ S'.companions.toCompanions _ _ _ _ _ _ _ (H.isCanonical_γ a)

/-- The comparison of right unitors, between composites of components. -/
def δIso (a : B) : S'.companions.tensor.map (𝟙 (H.obj a) ×ₘ H.ι.hom) ≫
    H.χApp a S.monoidalCompanions.unit ≫ H.map (S.monoidalCompanions.tensorUnit.rApp a) ≅
      S'.monoidalCompanions.tensorUnit.rApp (H.obj a) :=
  H.δ a

/-- The comparison of right unitors is canonical. -/
instance isCanonical_δIso (a : B) : S'.companions.toCompanions.IsCanonical (H.δIso a).hom :=
  H.isCanonical_δ a

/-- The right unit cell is canonical. -/
instance isCanonical_δFig (a : B) : S'.companions.toCompanions.IsCanonical
    (δFig (S := S.monoidalCompanions.tensorAssociator)
      (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
      (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom H.δ a).hom := by
  change S'.companions.toCompanions.IsCanonical
    ((λ_ (H.map (S.monoidalCompanions.tensorUnit.rInvApp a))).symm ≪≫
      whiskerRightIso (S'.monoidalCompanions.tensorUnit.rCounitIso (H.obj a)).symm
        (H.map (S.monoidalCompanions.tensorUnit.rInvApp a)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (S'.monoidalCompanions.tensorUnit.rInvApp (H.obj a))
          (whiskerRightIso (H.δIso a).symm (H.map (S.monoidalCompanions.tensorUnit.rInvApp a)) ≪≫
            α_ _ _ _ ≪≫ whiskerLeftIso (S'.companions.tensor.map (𝟙 (H.obj a) ×ₘ H.ι.hom))
              (α_ _ _ _ ≪≫ whiskerLeftIso (H.χApp a S.monoidalCompanions.unit)
                ((H.mapComp (S.monoidalCompanions.tensorUnit.rApp a)
                  (S.monoidalCompanions.tensorUnit.rInvApp a)).symm ≪≫
                  H.map₂Iso (S.monoidalCompanions.tensorUnit.rUnitIso a) ≪≫ H.mapId _) ≪≫
                  ρ_ (H.χApp a S.monoidalCompanions.unit)))).hom
  infer_instance

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The axiom (HTA1): both sides are canonical. -/
theorem hta1 : HTA1 (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom H.ω S.monoidalCompanions.pentagonator
    S'.monoidalCompanions.pentagonator := by
  intro a b c d
  dsimp only [hta1Left, hta1Right, TensorAssociator.tensorIso33, Pseudofunctor.mapComp₃,
    TensorAssociator.tensorNat, idNat]
  exact Companions.IsCanonical.eq (K := S'.companions.toCompanions) _ _

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The axiom (HTA2): both sides are canonical. -/
theorem hta2 : HTA2 (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom H.ω H.γ H.δ
    S.monoidalCompanions.twoUnitors S'.monoidalCompanions.twoUnitors := by
  intro a b
  dsimp only [hta2Left, hta2Right, TensorAssociator.tensorIso13, Pseudofunctor.mapComp₃,
    TwoUnitors.μFig]
  exact Companions.IsCanonical.eq (K := S'.companions.toCompanions) _ _

/-- A pseudofunctor that preserves strict tensor products and their units up to equality is a
monoidal homomorphism. -/
def monoidalHomomorphism : MonoidalHomomorphism S.monoidalBicategory S'.monoidalBicategory where
  toPseudofunctor := H.toPseudofunctor
  χ := H.χ
  ι := H.ι
  ω := H.ω
  ω_naturality := H.ω_naturality
  γ := H.γ
  γ_naturality := H.γ_naturality
  δ := H.δ
  δ_naturality := H.δ_naturality
  hta1 := H.hta1
  hta2 := H.hta2

end StrictTensorHom

end CategoryTheory.Bicategory

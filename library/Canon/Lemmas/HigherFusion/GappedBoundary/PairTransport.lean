/-
Transport of endomorphisms along pairs of equivalences.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Products.Basic

/-!
# Transport along pairs of equivalences

Let two pseudofunctors be jointly an equivalence on 1-morphisms.  Equivalences between the two
images of two objects come from an equivalence of the objects, so endomorphisms of one object
give endomorphisms of the other, whose images under a third pseudofunctor are conjugates by one
equivalence.

* `HigherFusion.exists_pair_transport`: the transport.
-/

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

universe w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {K₁ : Type u₁} [Bicategory.{w₁, v₁} K₁]
  {K₂ : Type u₂} [Bicategory.{w₂, v₂} K₂] {K₃ : Type u₃} [Bicategory.{w₃, v₃} K₃]

/-- The image of a composite of three. -/
def mapThree (F : Pseudofunctor K K₁) {a b c d : K} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map (f ≫ g ≫ h) ≅ F.map f ≫ F.map g ≫ F.map h :=
  F.mapComp _ _ ≪≫ whiskerLeftIso _ (F.mapComp _ _)

/-- **Transport along a pair of equivalences.** -/
theorem exists_pair_transport (F : Pseudofunctor K K₁) (G : Pseudofunctor K K₂)
    (H : Pseudofunctor K K₃)
    (hp : ∀ x y : K, ((F.mapFunctor x y).prod' (G.mapFunctor x y)).IsEquivalence) {t w : K}
    (a : F.obj t ≌ F.obj w) (b : G.obj t ≌ G.obj w) :
    ∃ κ : H.obj t ≌ H.obj w, ∀ s : t ⟶ t, ∃ l : w ⟶ w,
      Nonempty (F.map l ≅ a.inv ≫ F.map s ≫ a.hom) ∧
        Nonempty (G.map l ≅ b.inv ≫ G.map s ≫ b.hom) ∧
          Nonempty (H.map l ≅ κ.inv ≫ H.map s ≫ κ.hom) := by
  let P := fun x y : K => (F.mapFunctor x y).prod' (G.mapFunctor x y)
  have := hp
  let θ : t ⟶ w := (P t w).objPreimage (a.hom, b.hom)
  let θ' : w ⟶ t := (P w t).objPreimage (a.inv, b.inv)
  let e : (F.map θ, G.map θ) ≅ (a.hom, b.hom) := (P t w).objObjPreimageIso _
  let e' : (F.map θ', G.map θ') ≅ (a.inv, b.inv) := (P w t).objObjPreimageIso _
  let eF : F.map θ ≅ a.hom := (CategoryTheory.Prod.fst _ _).mapIso e
  let eG : G.map θ ≅ b.hom := (CategoryTheory.Prod.snd _ _).mapIso e
  let eF' : F.map θ' ≅ a.inv := (CategoryTheory.Prod.fst _ _).mapIso e'
  let eG' : G.map θ' ≅ b.inv := (CategoryTheory.Prod.snd _ _).mapIso e'
  let η : 𝟙 t ≅ θ ≫ θ' := (P t t).preimageIso (Iso.prod
    (F.mapId t ≪≫ a.unit ≪≫ whiskerRightIso eF.symm _ ≪≫ whiskerLeftIso _ eF'.symm ≪≫
      (F.mapComp _ _).symm)
    (G.mapId t ≪≫ b.unit ≪≫ whiskerRightIso eG.symm _ ≪≫ whiskerLeftIso _ eG'.symm ≪≫
      (G.mapComp _ _).symm))
  let ε : θ' ≫ θ ≅ 𝟙 w := (P w w).preimageIso (Iso.prod
    (F.mapComp _ _ ≪≫ whiskerRightIso eF' _ ≪≫ whiskerLeftIso _ eF ≪≫ a.counit ≪≫
      (F.mapId w).symm)
    (G.mapComp _ _ ≪≫ whiskerRightIso eG' _ ≪≫ whiskerLeftIso _ eG ≪≫ b.counit ≪≫
      (G.mapId w).symm))
  refine ⟨Equivalence.mkOfAdjointifyCounit (f := H.map θ) (g := H.map θ')
    ((H.mapId t).symm ≪≫ H.map₂Iso η ≪≫ H.mapComp _ _)
    ((H.mapComp _ _).symm ≪≫ H.map₂Iso ε ≪≫ H.mapId w), fun s => ⟨θ' ≫ s ≫ θ, ?_, ?_, ⟨?_⟩⟩⟩
  · exact ⟨mapThree F θ' s θ ≪≫ whiskerRightIso eF' _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ eF)⟩
  · exact ⟨mapThree G θ' s θ ≪≫ whiskerRightIso eG' _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ eG)⟩
  · exact mapThree H θ' s θ

end HigherFusion

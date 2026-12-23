/-
The half-braidings of half-braided endofunctors are compared with the braiding.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassedMergingNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpHomomorphism

/-!
# The half-braidings and the braiding

Half-braided endofunctors of a module 2-category form a braided monoidal 2-category with a monoidal
homomorphism to the endofunctors over the endofunctors, and their images are half-braided. Under the
homomorphism these half-braidings are the braiding.

* `FurtherProofs.EmergentFermions.sharpBraidCell`: the comparison.
* `FurtherProofs.EmergentFermions.sharpBraidCell_naturality`: it is natural.
* `FurtherProofs.EmergentFermions.reads_sharpBraidCell`: at an object it is an identity.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- An identity moved past a 1-morphism and forgotten. -/
theorem core_readsSharpBraid {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c : Q} {h h' : a ⟶ b}
    {g g' : b ⟶ c} {t : h ≅ h'} {t' : g ≅ g'} {u : 𝟙 a ≫ h ≅ h'} (hu : u = λ_ h ≪≫ t)
    {u' : 𝟙 b ≫ g ≅ g'} (hu' : u' = λ_ g ≪≫ t') :
    Reads ((α_ h (𝟙 b) g).symm ≪≫ whiskerRightIso (ρ_ h ≪≫ (λ_ h).symm) g).hom (readComp t u')
      (readComp u t') (𝟙 (h' ≫ g')) := by
  subst hu hu'
  simp [Reads, readComp]

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

section

variable (X Y : HalfBraided (LinearModuleEnd.monoidal k A))

/-- **The comparison of the half-braidings with the braiding.** -/
def sharpBraidCell : CentralBraidingCell L.braided (sharpHomomorphism L)
    (fun X ↦ sharpBraiding X) X Y :=
  sharpBraidIso L X Y

/-- The comparison at an object is an identity. -/
theorem reads_sharpBraidCell (m : M) {p : X.obj.1.obj (Y.obj.1.obj m) ⟶ Y.obj.1.obj (X.obj.1.obj m)}
    {q : Y.obj.1.obj (X.obj.1.obj m) ⟶ X.obj.1.obj (Y.obj.1.obj m)} {t : sharpApp Y X.obj m ≅ p}
    {t' : sharpApp X Y.obj m ≅ q} {u : ((sharpTensor L).app (X, Y)).hom.trans.app m ≅ p}
    (hu : u = readSharpTensor L X Y m ≪≫ t)
    {u' : ((sharpTensor L).app (Y, X)).hom.trans.app m ≅ q}
    (hu' : u' = readSharpTensor L Y X m ≪≫ t') :
    Reads (cellApp k (evalModule k A) (sharpBraidCell L X Y).hom m) (readComp t u')
      (readComp u t') (𝟙 (p ≫ q)) :=
  core_readsSharpBraid (Q := M) hu hu'

end

/-- **The comparison is natural** in the half-braided endofunctors. -/
theorem sharpBraidCell_naturality {X Y X' Y' : HalfBraided (LinearModuleEnd.monoidal k A)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map f) (sharp.map g) ◁
          (sharpBraidCell L X' Y').hom ≫
        (pasteNat (tensorComparisonNat (sharpHomomorphism L).χ.hom f g)
          ((sharpHomomorphism L).toPseudofunctor.mapSquare (L.braided.braiding.bNat f g))).hom =
      (pasteNat (crossSquare (sharpBraiding X).squares (sharpCell f) (sharp.map g))
          (tensorComparisonNat (sharpHomomorphism L).χ.hom g f)).hom ≫
        (sharpBraidCell L X Y).hom ▷ sharp.map (L.monoidal.tensorHom g f) :=
  (SquareComm.associator_inv _ _ _).comp
    ((sharpPassIso_naturality f g L).whiskerRight (sharp.mapSquare (L.braid.bNat f g)))

end FurtherProofs.EmergentFermions

end

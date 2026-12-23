/-
The half-braiding of a composite of two endofunctors of a module 2-category, at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionPentagon

/-!
# The half-braiding of a composite of two endofunctors at an object

The composite half-braiding of two half-braided endofunctors `X` and `Y` of a module 2-category
passes an endofunctor `G` first through `Y`, then through `X`. At an object the associators between
are identities.

* `FurtherProofs.EmergentFermions.readTensorBraiding`: the composite half-braiding at an object.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Dropping the identities of a composite half-braiding. -/
theorem core_readTensorBraiding {a b c : Q} {T : a ⟶ b} {Bi : b ⟶ b} {V : b ⟶ c}
    {t : a ⟶ b} {v : b ⟶ c} (e : T ≅ t) (bi : Bi ≅ 𝟙 b) (e' : V ≅ v) :
    λ_ _ ≪≫ readComp e (whiskerRightIso bi (V ≫ 𝟙 c) ≪≫ λ_ _ ≪≫ ρ_ _ ≪≫ e') =
      readComp (Iso.refl (𝟙 a)) (readComp e (readComp bi (readComp e' (Iso.refl (𝟙 c))))) ≪≫
        readDrop t v := by
  ext
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

variable (X Y : HalfBraided (LinearModuleEnd.monoidal k A)) (G : LinearModuleEnd k A) (m : M)

/-- The composite half-braiding of a tensor product, at an object. -/
def readTensorBraiding :
    (tensorFamily X.braiding.app Y.braiding.app G).hom.trans.app m ≅
      sharpApp Y G (X.obj.1.obj m) ≫ Y.obj.1.map (sharpApp X G m) :=
  λ_ _ ≪≫ readComp (OppEnd.readRight k A (Y.braiding.app G) X.obj m)
    (whiskerRightIso (readInvAssoc k A X.obj G Y.obj m) _ ≪≫ λ_ _ ≪≫ ρ_ _ ≪≫
      OppEnd.readLeft k A Y.obj (X.braiding.app G) m)

/-- The composite half-braiding reads componentwise. -/
theorem readTensorBraiding_eq : readTensorBraiding X Y G m =
    readComp (Iso.refl (𝟙 _)) (readComp (OppEnd.readRight k A (Y.braiding.app G) X.obj m)
      (readComp (readInvAssoc k A X.obj G Y.obj m)
        (readComp (OppEnd.readLeft k A Y.obj (X.braiding.app G) m) (Iso.refl (𝟙 _))))) ≪≫
      readDrop _ _ :=
  core_readTensorBraiding (Q := M) _ _ _

end FurtherProofs.EmergentFermions

end

/-
Half-braidings of module endofunctors, read at an object.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure

/-!
# Half-braidings of module endofunctors at an object

In the bicategory of linear module endofunctors, with `F ⊗ G` the composite of `G` and `F`, the
associators have identity components. So at an object `m` a monoidality cell of a family `h` of
1-morphisms `P ⊗ X ⟶ X ⊗ P` compares `h_{X ⊗ Y}` with `h_X` followed by the image of `h_Y`, and the
naturality square of `h` at an associator compares the two bracketings of a threefold product.

* `FurtherProofs.EmergentFermions.splitIso`: the monoidality cell.
* `FurtherProofs.EmergentFermions.regroupIso`: the square at an associator.
* `FurtherProofs.EmergentFermions.reads_splitIso`: the cell reads as coherence along `splitIso`.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A cell between threefold composites with identities reads as coherence along itself. -/
theorem core_readsSplit {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o p q : Q} {H : o ⟶ q} {F f : o ⟶ p}
    {G g : p ⟶ q} (e : F ≅ f) (e' : G ≅ g) (R : 𝟙 o ≫ H ≫ 𝟙 q ≅ F ≫ 𝟙 p ≫ G) :
    Reads R.hom
      (readComp (Iso.refl _) (readComp ((ρ_ _).symm ≪≫ (λ_ _).symm ≪≫ R ≪≫
        readComp e (readComp (Iso.refl _) e') ≪≫ whiskerLeftIso _ (λ_ _)) (Iso.refl _)))
      (readComp e (readComp (Iso.refl _) e')) (passTensorCell f g) := by
  have h : (λ_ (f ≫ g)).inv ≫ (ρ_ (𝟙 o ≫ f ≫ g)).inv ≫ (α_ (𝟙 o) (f ≫ g) (𝟙 q)).hom ≫
      passTensorCell f g = f ◁ (λ_ g).inv := by
    bicategory
  simp [Reads, readComp, h]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {P : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}

/-- A monoidality cell at an object: `h_{X ⊗ Y}` as `h_X` followed by the image of `h_Y`. -/
def splitIso {X Y : LinearModuleEnd k A}
    (R : MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y) (m : M) :
    (h ((OppEnd.monoidal k A).tensorObj X Y)).hom.trans.app m ≅
      (h X).hom.trans.app (Y.1.obj m) ≫ X.1.map ((h Y).hom.trans.app m) :=
  (ρ_ _).symm ≪≫ (λ_ _).symm ≪≫ cellIso k A R m ≪≫
    readComp (readRight k A (h X) Y m)
      (readComp (readAssoc k A X P Y m) (readLeft k A X (h Y) m)) ≪≫
    whiskerLeftIso _ (λ_ _)

/-- A monoidality cell reads as coherence along `splitIso`. -/
theorem reads_splitIso {X Y : LinearModuleEnd k A}
    (R : MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y) (m : M) :
    Reads (cellApp k A R.hom m)
      (readComp (readAssoc k A P X Y m)
        (readComp (splitIso k A R m) (readAssoc k A X Y P m)))
      (readComp (readRight k A (h X) Y m)
        (readComp (readAssoc k A X P Y m) (readLeft k A X (h Y) m)))
      (passTensorCell ((h X).hom.trans.app (Y.1.obj m)) (X.1.map ((h Y).hom.trans.app m))) :=
  core_readsSplit (Q := M) (readRight k A (h X) Y m) (readLeft k A X (h Y) m) (cellIso k A R m)

/-- The square of `h` at an associator, at an object: `h` at `X ⊗ (Y ⊗ Z)` and `(X ⊗ Y) ⊗ Z`. -/
def regroupIso (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (X Y Z : LinearModuleEnd k A) (m : M) :
    (h ((OppEnd.monoidal k A).tensorObj X
      ((OppEnd.monoidal k A).tensorObj Y Z))).hom.trans.app m ≅
    (h ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj X Y)
      Z)).hom.trans.app m :=
  (λ_ _).symm ≪≫
    whiskerRightIso (readLeft k A P ((OppEnd.monoidal k A).assocApp X Y Z) m ≪≫
      P.1.mapId _).symm _ ≪≫
    cellIso k A (n ((OppEnd.monoidal k A).assocApp X Y Z)) m ≪≫
    whiskerLeftIso _ (readRight k A ((OppEnd.monoidal k A).assocApp X Y Z) P m ≪≫
      readAssoc k A X Y Z (P.1.obj m)) ≪≫ ρ_ _

end FurtherProofs.EmergentFermions

end

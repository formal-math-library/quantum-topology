/-
Zero 1-morphisms through the zigzags of dual pairs in a linear monoidal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# Zero 1-morphisms and dual pairs

In a linear monoidal 2-category a tensor product of 1-morphisms with a zero factor is zero, so
the zigzag of a dual pair `(L, R)` shows that a 1-morphism into `L`, into `A ⊗ L` or into
`R ⊗ X` is zero as soon as its pairing with the evaluation is zero. The last case uses the
second triangle of the duality at every object.

## Main results

* `HigherFusion.triangleRightApp`: the second triangle at an object `R ⊗ X`.
* `HigherFusion.isZero_of_tensor_comp_ev`, `HigherFusion.isZero_of_assoc_comp_ev`,
  `HigherFusion.isZero_of_comp_evPath`: the three detection lemmas.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] (M : MonoidalBicategory B)

/-- The left unitor followed by its inverse is the identity. -/
def lHomInvId (X : B) : 𝟙 _ ≅ M.tensorUnit.lApp X ≫ M.lInv X :=
  (M.unitorCells X X (𝟙 X)).1

/-- The inverse left unitor is natural in 1-morphisms. -/
def lInvNat {X Y : B} (f : X ⟶ Y) :
    f ≫ M.lInv Y ≅ M.lInv X ≫ M.tensorHom (𝟙 M.tensorUnit.unit) f :=
  (M.unitorCells X Y f).2.2.2.2.1

/-- The inverse right unitor is natural in 1-morphisms. -/
def rInvNat {X Y : B} (f : X ⟶ Y) :
    f ≫ M.rInv Y ≅ M.rInv X ≫ M.tensorHom f (𝟙 M.tensorUnit.unit) :=
  (M.unitorCells X Y f).2.2.2.2.2

/-- Composing the inverse left unitor of `R`, tensored with `X`, with the associator gives the
inverse left unitor of `R ⊗ X`. -/
def leftUnitInvTensor (R X : B) :
    M.tensorHom (M.lInv R) (𝟙 X) ≫ M.assocApp M.tensorUnit.unit R X ≅
      M.lInv (M.tensorObj R X) :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso _ (lHomInvId M (M.tensorObj R X)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.lInv R) (𝟙 X))
      (whiskerRightIso (M.twoUnitors.leftApp R X) (M.lInv (M.tensorObj R X))) ≪⊗≫
    whiskerRightIso (M.compRightId (M.lInv R) (M.tensorUnit.lApp R) X ≪≫
      M.tensorHomIso (M.lInvHomId R) (Iso.refl (𝟙 X)) ≪≫ M.tensorIdIso R X)
      (M.lInv (M.tensorObj R X)) ≪≫ λ_ _

/-- Tensoring the inverse right unitor of `L` with `A` is the inverse right unitor of `A ⊗ L`
followed by the associator. -/
def rightUnitInvTensor (A L : B) :
    M.tensorHom (𝟙 A) (M.rInv L) ≅
      M.rInv (M.tensorObj A L) ≫ M.assocApp A L M.tensorUnit.unit :=
  (λ_ _).symm ≪≫
    whiskerRightIso (M.rInvHomId (M.tensorObj A L)).symm (M.tensorHom (𝟙 A) (M.rInv L)) ≪⊗≫
    whiskerLeftIso (M.rInv (M.tensorObj A L))
      (whiskerRightIso (M.twoUnitors.rightApp A L).symm (M.tensorHom (𝟙 A) (M.rInv L))) ≪⊗≫
    whiskerLeftIso (M.rInv (M.tensorObj A L))
      (whiskerLeftIso (M.assocApp A L M.tensorUnit.unit)
        (M.compLeftId A (M.tensorUnit.rApp L) (M.rInv L) ≪≫
          M.tensorHomIso (Iso.refl (𝟙 A)) (M.rHomInvId L) ≪≫ M.tensorIdIso A _) ≪≫ ρ_ _)

/-- The pentagon with one associator inverted on the right:
`a ≫ (1 ⊗ a•) ≅ a• ≫ (a ⊗ 1) ≫ a`. -/
def assocPentagon (A L X Y : B) :
    M.assocApp A L (M.tensorObj X Y) ≫ M.tensorHom (𝟙 A) (M.assocInvApp L X Y) ≅
      M.assocInvApp (M.tensorObj A L) X Y ≫ M.tensorHom (M.assocApp A L X) (𝟙 Y) ≫
        M.assocApp A (M.tensorObj L X) Y :=
  (λ_ _).symm ≪≫
    whiskerRightIso (M.assocInvHomId (M.tensorObj A L) X Y).symm _ ≪⊗≫
    whiskerLeftIso (M.assocInvApp (M.tensorObj A L) X Y)
      (whiskerRightIso (M.pentagonator.app A L X Y).symm
        (M.tensorHom (𝟙 A) (M.assocInvApp L X Y))) ≪⊗≫
    whiskerLeftIso (M.assocInvApp (M.tensorObj A L) X Y)
      (whiskerLeftIso (M.tensorHom (M.assocApp A L X) (𝟙 Y))
        (whiskerLeftIso (M.assocApp A (M.tensorObj L X) Y)
          (M.compLeftId A (M.assocApp L X Y) (M.assocInvApp L X Y) ≪≫
            M.tensorHomIso (Iso.refl (𝟙 A)) (M.assocHomInvId L X Y) ≪≫ M.tensorIdIso A _) ≪≫
          ρ_ _))

/-- Tensoring the inverse left unitor of `A` with `L` is the inverse right unitor of `L`,
tensored with `A`, followed by the associator. -/
def unitInvMiddle (L A : B) :
    M.tensorHom (𝟙 L) (M.lInv A) ≅
      M.tensorHom (M.rInv L) (𝟙 A) ≫ M.assocApp L M.tensorUnit.unit A :=
  (λ_ _).symm ≪≫
    whiskerRightIso ((M.tensorIdIso L A).symm ≪≫
      M.tensorHomIso (M.rInvHomId L).symm (Iso.refl (𝟙 A)) ≪≫
      (M.compRightId (M.rInv L) (M.tensorUnit.rApp L) A).symm)
      (M.tensorHom (𝟙 L) (M.lInv A)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rInv L) (𝟙 A))
      (whiskerRightIso (M.twoUnitors.middleApp L A).symm (M.tensorHom (𝟙 L) (M.lInv A))) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rInv L) (𝟙 A))
      (whiskerLeftIso (M.assocApp L M.tensorUnit.unit A)
        (M.compLeftId L (M.tensorUnit.lApp A) (M.lInv A) ≪≫
          M.tensorHomIso (Iso.refl (𝟙 L)) (lHomInvId M A).symm ≪≫
          M.tensorIdIso L _) ≪≫ ρ_ _)

/-- The pentagon with the first and last associators inverted:
`a ≫ (1 ⊗ a) ≫ a• ≅ (a• ⊗ 1) ≫ a`. -/
def pentagonInvLeft (X Y Z W : B) :
    M.assocApp X (M.tensorObj Y Z) W ≫ M.tensorHom (𝟙 X) (M.assocApp Y Z W) ≫
        M.assocInvApp X Y (M.tensorObj Z W) ≅
      M.tensorHom (M.assocInvApp X Y Z) (𝟙 W) ≫ M.assocApp (M.tensorObj X Y) Z W :=
  (λ_ _).symm ≪≫
    whiskerRightIso ((M.tensorIdIso _ W).symm ≪≫
      M.tensorHomIso (M.assocInvHomId X Y Z).symm (Iso.refl (𝟙 W)) ≪≫
      (M.compRightId (M.assocInvApp X Y Z) (M.assocApp X Y Z) W).symm) _ ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocInvApp X Y Z) (𝟙 W))
      (whiskerRightIso (M.pentagonator.app X Y Z W) (M.assocInvApp X Y (M.tensorObj Z W))) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocInvApp X Y Z) (𝟙 W) ≫
        M.assocApp (M.tensorObj X Y) Z W)
      (M.assocHomInvId X Y (M.tensorObj Z W)) ≪≫ ρ_ _

/-- The 1-morphism `A ⟶ R ⊗ (L ⊗ A)` creating a pair in front of `A`. -/
abbrev coevalPath (P : M.DualPair) (A : B) :
    A ⟶ M.tensorObj P.right (M.tensorObj P.left A) :=
  M.lInv A ≫ M.tensorHom P.coev (𝟙 A) ≫ M.assocApp P.right P.left A

/-- The 1-morphism `L ⊗ (R ⊗ A) ⟶ A` evaluating a pair in front of `A`. -/
abbrev evalPath (P : M.DualPair) (A : B) :
    M.tensorObj P.left (M.tensorObj P.right A) ⟶ A :=
  M.assocInvApp P.left P.right A ≫ M.tensorHom P.ev (𝟙 A) ≫ M.tensorUnit.lApp A

/-- Creating a pair commutes with 1-morphisms. -/
def coevalPathSq (P : M.DualPair) {A A' : B} (g : A ⟶ A') :
    g ≫ coevalPath M P A' ≅
      coevalPath M P A ≫ M.tensorHom (𝟙 P.right) (M.tensorHom (𝟙 P.left) g) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (lInvNat M g)
      (M.tensorHom P.coev (𝟙 A') ≫ M.assocApp P.right P.left A') ≪⊗≫
    whiskerLeftIso (M.lInv A) (whiskerRightIso
      (M.interchange' P.coev g ≪≫ (M.interchange P.coev g).symm)
      (M.assocApp P.right P.left A')) ≪⊗≫
    whiskerLeftIso (M.lInv A ≫ M.tensorHom P.coev (𝟙 A))
      (whiskerRightIso (M.tensorHomIso (M.tensorIdIso P.right P.left).symm (Iso.refl g))
          (M.assocApp P.right P.left A') ≪≫
        M.assocNat (𝟙 P.right) (𝟙 P.left) g) ≪⊗≫ Iso.refl _

/-- Evaluating a pair commutes with 1-morphisms. -/
def evalPathSq (P : M.DualPair) {A A' : B} (h : A ⟶ A') :
    M.tensorHom (𝟙 P.left) (M.tensorHom (𝟙 P.right) h) ≫ evalPath M P A' ≅
      evalPath M P A ≫ h :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (M.assocInvNat (𝟙 P.left) (𝟙 P.right) h)
      (M.tensorHom P.ev (𝟙 A') ≫ M.tensorUnit.lApp A') ≪⊗≫
    whiskerLeftIso (M.assocInvApp P.left P.right A) (whiskerRightIso
      (whiskerRightIso (M.tensorHomIso (M.tensorIdIso P.left P.right) (Iso.refl h))
          (M.tensorHom P.ev (𝟙 A')) ≪≫
        M.interchange' P.ev h ≪≫ (M.interchange P.ev h).symm)
      (M.tensorUnit.lApp A')) ≪⊗≫
    whiskerLeftIso (M.assocInvApp P.left P.right A ≫ M.tensorHom P.ev (𝟙 A))
      (M.tensorUnit.lNat h) ≪⊗≫ Iso.refl _

/-- The first triangle of a duality at `L ⊗ A`. -/
def triangleLeftApp (P : M.DualPair) (A : B) :
    M.tensorHom (𝟙 P.left) (coevalPath M P A) ≫ evalPath M P (M.tensorObj P.left A) ≅
      𝟙 (M.tensorObj P.left A) :=
  whiskerRightIso
      ((M.compLeftId P.left (M.lInv A)
          (M.tensorHom P.coev (𝟙 A) ≫ M.assocApp P.right P.left A)).symm ≪≫
        whiskerLeftIso _
          (M.compLeftId P.left (M.tensorHom P.coev (𝟙 A)) (M.assocApp P.right P.left A)).symm)
      (evalPath M P (M.tensorObj P.left A)) ≪⊗≫
    whiskerRightIso (unitInvMiddle M P.left A)
      (M.tensorHom (𝟙 P.left) (M.tensorHom P.coev (𝟙 A)) ≫
        M.tensorHom (𝟙 P.left) (M.assocApp P.right P.left A) ≫
        evalPath M P (M.tensorObj P.left A)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rInv P.left) (𝟙 A))
      (whiskerRightIso (M.assocNat (𝟙 P.left) P.coev (𝟙 A)).symm
        (M.tensorHom (𝟙 P.left) (M.assocApp P.right P.left A) ≫
          evalPath M P (M.tensorObj P.left A))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rInv P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom (𝟙 P.left) P.coev) (𝟙 A))
      (whiskerRightIso (pentagonInvLeft M P.left P.right P.left A)
        (M.tensorHom P.ev (𝟙 (M.tensorObj P.left A)) ≫
          M.tensorUnit.lApp (M.tensorObj P.left A))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rInv P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom (𝟙 P.left) P.coev) (𝟙 A) ≫
        M.tensorHom (M.assocInvApp P.left P.right P.left) (𝟙 A))
      (whiskerRightIso
        (whiskerLeftIso (M.assocApp (M.tensorObj P.left P.right) P.left A)
            (M.tensorHomIso (Iso.refl P.ev) (M.tensorIdIso P.left A).symm) ≪≫
          (M.assocNat P.ev (𝟙 P.left) (𝟙 A)).symm)
        (M.tensorUnit.lApp (M.tensorObj P.left A))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rInv P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom (𝟙 P.left) P.coev) (𝟙 A) ≫
        M.tensorHom (M.assocInvApp P.left P.right P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom P.ev (𝟙 P.left)) (𝟙 A))
      (M.twoUnitors.leftApp P.left A) ≪⊗≫
    (M.pathTensorId (M.rInv P.left) (M.tensorHom (𝟙 P.left) P.coev)
      (M.assocInvApp P.left P.right P.left) (M.tensorHom P.ev (𝟙 P.left))
      (M.tensorUnit.lApp P.left) A).symm ≪≫
    M.tensorHomIso P.cuspLeft (Iso.refl (𝟙 A)) ≪≫ M.tensorIdIso P.left A

/-- The second triangle of a duality at `R ⊗ X`: creating a pair in front of `R ⊗ X` and
evaluating it with the first factor is isomorphic to the identity. -/
def triangleRightApp (P : M.DualPair) (X : B) :
    coevalPath M P (M.tensorObj P.right X) ≫ M.tensorHom (𝟙 P.right) (evalPath M P X) ≅
      𝟙 (M.tensorObj P.right X) :=
  (whiskerRightIso (whiskerRightIso (leftUnitInvTensor M P.right X).symm
      (M.tensorHom P.coev (𝟙 (M.tensorObj P.right X)) ≫
        M.assocApp P.right P.left (M.tensorObj P.right X)))
    (M.tensorHom (𝟙 P.right) (evalPath M P X))) ≪⊗≫
  whiskerLeftIso (M.tensorHom (M.lInv P.right) (𝟙 X))
    (whiskerRightIso
      (whiskerLeftIso (M.assocApp M.tensorUnit.unit P.right X)
          (M.tensorHomIso (Iso.refl P.coev) (M.tensorIdIso P.right X).symm) ≪≫
        (M.assocNat P.coev (𝟙 P.right) (𝟙 X)).symm)
      (M.assocApp P.right P.left (M.tensorObj P.right X) ≫
        M.tensorHom (𝟙 P.right) (evalPath M P X))) ≪⊗≫
  whiskerLeftIso (M.tensorHom (M.lInv P.right) (𝟙 X) ≫
      M.tensorHom (M.tensorHom P.coev (𝟙 P.right)) (𝟙 X))
    (whiskerRightIso (M.pentagonator.app P.right P.left P.right X).symm
      (M.tensorHom (𝟙 P.right) (evalPath M P X))) ≪⊗≫
  whiskerLeftIso (M.tensorHom (M.lInv P.right) (𝟙 X) ≫
      M.tensorHom (M.tensorHom P.coev (𝟙 P.right)) (𝟙 X) ≫
      M.tensorHom (M.assocApp P.right P.left P.right) (𝟙 X))
    (whiskerLeftIso (M.assocApp P.right (M.tensorObj P.left P.right) X)
      (M.compLeftId P.right (M.assocApp P.left P.right X) (evalPath M P X) ≪≫
        M.tensorHomIso (Iso.refl (𝟙 P.right))
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso (M.assocHomInvId P.left P.right X) _ ≪≫ λ_ _) ≪≫
        (M.compLeftId P.right (M.tensorHom P.ev (𝟙 X)) (M.tensorUnit.lApp X)).symm)) ≪⊗≫
  whiskerLeftIso (M.tensorHom (M.lInv P.right) (𝟙 X) ≫
      M.tensorHom (M.tensorHom P.coev (𝟙 P.right)) (𝟙 X) ≫
      M.tensorHom (M.assocApp P.right P.left P.right) (𝟙 X))
    (whiskerRightIso (M.assocNat (𝟙 P.right) P.ev (𝟙 X)).symm
      (M.tensorHom (𝟙 P.right) (M.tensorUnit.lApp X))) ≪⊗≫
  whiskerLeftIso (M.tensorHom (M.lInv P.right) (𝟙 X) ≫
      M.tensorHom (M.tensorHom P.coev (𝟙 P.right)) (𝟙 X) ≫
      M.tensorHom (M.assocApp P.right P.left P.right) (𝟙 X) ≫
      M.tensorHom (M.tensorHom (𝟙 P.right) P.ev) (𝟙 X))
    (M.twoUnitors.middleApp P.right X) ≪⊗≫
  (M.pathTensorId (M.lInv P.right) (M.tensorHom P.coev (𝟙 P.right))
      (M.assocApp P.right P.left P.right) (M.tensorHom (𝟙 P.right) P.ev)
      (M.tensorUnit.rApp P.right) X).symm ≪≫
  M.tensorHomIso P.cuspRight (Iso.refl (𝟙 X)) ≪≫ M.tensorIdIso P.right X

/-- A 1-morphism into the left object of a dual pair is recovered from its pairing with the
evaluation. -/
def leftMateIso (P : M.DualPair) {W : B} (ι : W ⟶ P.left) :
    ι ≅ M.rInv W ≫ M.tensorHom (𝟙 W) P.coev ≫ M.assocInvApp W P.right P.left ≫
      M.tensorHom (M.tensorHom ι (𝟙 P.right) ≫ P.ev) (𝟙 P.left) ≫
      M.tensorUnit.lApp P.left :=
  let cusp : 𝟙 P.left ≅ M.rInv P.left ≫ M.tensorHom (𝟙 P.left) P.coev ≫
      M.assocInvApp P.left P.right P.left ≫ M.tensorHom P.ev (𝟙 P.left) ≫
      M.tensorUnit.lApp P.left := P.cuspLeft.symm
  (ρ_ ι).symm ≪≫ whiskerLeftIso ι cusp ≪⊗≫
    whiskerRightIso (rInvNat M ι)
      (M.tensorHom (𝟙 P.left) P.coev ≫ M.assocInvApp P.left P.right P.left ≫
        M.tensorHom P.ev (𝟙 P.left) ≫ M.tensorUnit.lApp P.left) ≪⊗≫
    whiskerLeftIso (M.rInv W) (whiskerRightIso
      (M.interchange ι P.coev ≪≫ (M.interchange' ι P.coev).symm)
      (M.assocInvApp P.left P.right P.left ≫ M.tensorHom P.ev (𝟙 P.left) ≫
        M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso (M.rInv W ≫ M.tensorHom (𝟙 W) P.coev) (whiskerRightIso
      (whiskerRightIso (M.tensorHomIso (Iso.refl ι) (M.tensorIdIso P.right P.left).symm)
          (M.assocInvApp P.left P.right P.left) ≪≫
        M.assocInvNat ι (𝟙 P.right) (𝟙 P.left))
      (M.tensorHom P.ev (𝟙 P.left) ≫ M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso (M.rInv W ≫ M.tensorHom (𝟙 W) P.coev ≫ M.assocInvApp W P.right P.left)
      (whiskerRightIso (M.compRightId (M.tensorHom ι (𝟙 P.right)) P.ev P.left)
        (M.tensorUnit.lApp P.left)) ≪⊗≫ Iso.refl _

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {M} (hM : M.IsLinear k)

include hM

omit [LocallyLinear k B] in
/-- A tensor product with a zero second factor is zero. -/
theorem isZero_tensor_right {a b a' b' : B} (f : a ⟶ b) {g : a' ⟶ b'} (hg : IsZero g) :
    IsZero (M.tensorHom f g) := by
  have h := hM.map₂_add_smul_right (𝟙 f) (0 : g ⟶ g) 0 1
  rw [smul_zero, add_zero, one_smul, left_eq_add] at h
  rw [IsZero.iff_id_eq_zero, ← h, ← (IsZero.iff_id_eq_zero g).1 hg]
  exact (M.tensor.map₂_id (f ×ₘ g)).symm

omit [LocallyLinear k B] in
/-- A tensor product with a zero first factor is zero. -/
theorem isZero_tensor_left {a b a' b' : B} {f : a ⟶ b} (hf : IsZero f) (g : a' ⟶ b') :
    IsZero (M.tensorHom f g) := by
  have h := hM.map₂_add_smul_left (0 : f ⟶ f) 0 (𝟙 g) 1
  rw [smul_zero, add_zero, one_smul, left_eq_add] at h
  rw [IsZero.iff_id_eq_zero, ← h, ← (IsZero.iff_id_eq_zero f).1 hf]
  exact (M.tensor.map₂_id (f ×ₘ g)).symm

/-- A 1-morphism into the left object of a dual pair is zero if its pairing with the evaluation
is zero. -/
theorem isZero_of_tensor_comp_ev (P : M.DualPair) {W : B} (ι : W ⟶ P.left)
    (h : IsZero (M.tensorHom ι (𝟙 P.right) ≫ P.ev)) : IsZero ι :=
  (isZero_comp_right k _ (isZero_comp_right k _ (isZero_comp_right k _
    (isZero_comp_left k (isZero_tensor_left hM h (𝟙 P.left)) _)))).of_iso
    (leftMateIso M P ι)

/-- A 1-morphism into `A ⊗ L`, for the left object `L` of a dual pair, is zero if its pairing
with the evaluation is zero. -/
theorem isZero_of_assoc_comp_ev (P : M.DualPair) {A W : B} (ι : W ⟶ M.tensorObj A P.left)
    (h : IsZero (M.tensorHom ι (𝟙 P.right) ≫ M.assocApp A P.left P.right ≫
      M.tensorHom (𝟙 A) P.ev)) : IsZero ι := by
  have h1 : IsZero (M.tensorHom (M.tensorHom ι (𝟙 P.right)) (𝟙 P.left) ≫
      M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left) ≫
      M.tensorHom (M.tensorHom (𝟙 A) P.ev) (𝟙 P.left)) :=
    (isZero_tensor_left hM h (𝟙 P.left)).of_iso
      (whiskerLeftIso _ (M.compRightId _ _ _) ≪≫ M.compRightId _ _ _)
  have h2 : IsZero (M.rInv W ≫ M.tensorHom (𝟙 W) P.coev ≫ M.assocInvApp W P.right P.left ≫
      (M.tensorHom (M.tensorHom ι (𝟙 P.right)) (𝟙 P.left) ≫
        M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left) ≫
        M.tensorHom (M.tensorHom (𝟙 A) P.ev) (𝟙 P.left)) ≫
      M.assocApp A M.tensorUnit.unit P.left ≫
      M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left)) :=
    isZero_comp_right k _ (isZero_comp_right k _ (isZero_comp_right k _
      (isZero_comp_left k h1 _)))
  refine h2.of_iso ((ρ_ ι).symm ≪≫
    whiskerLeftIso ι ((M.tensorIdIso A P.left).symm ≪≫
      M.tensorHomIso (Iso.refl (𝟙 A)) P.cuspLeft.symm ≪≫ M.idTensorPath A (M.rInv P.left)
          (M.tensorHom (𝟙 P.left) P.coev)
          (M.assocInvApp P.left P.right P.left) (M.tensorHom P.ev (𝟙 P.left))
          (M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso ι (whiskerRightIso (rightUnitInvTensor M A P.left)
      (M.tensorHom (𝟙 A) (M.tensorHom (𝟙 P.left) P.coev) ≫
        M.tensorHom (𝟙 A) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (ι ≫ M.rInv (M.tensorObj A P.left)) (whiskerRightIso
      ((M.assocNat (𝟙 A) (𝟙 P.left) P.coev).symm ≪≫
        whiskerRightIso (M.tensorHomIso (M.tensorIdIso A P.left) (Iso.refl P.coev))
          (M.assocApp A P.left (M.tensorObj P.right P.left)))
      (M.tensorHom (𝟙 A) (M.assocInvApp P.left P.right P.left) ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (ι ≫ M.rInv (M.tensorObj A P.left) ≫
        M.tensorHom (𝟙 (M.tensorObj A P.left)) P.coev)
      (whiskerRightIso (assocPentagon M A P.left P.right P.left)
        (M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)) ≫
          M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerRightIso (rInvNat M ι)
      (M.tensorHom (𝟙 (M.tensorObj A P.left)) P.coev ≫
        M.assocInvApp (M.tensorObj A P.left) P.right P.left ≫
        M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left) ≫
        M.assocApp A (M.tensorObj P.left P.right) P.left ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left)) ≪⊗≫
    whiskerLeftIso (M.rInv W) (whiskerRightIso
      (M.interchange ι P.coev ≪≫ (M.interchange' ι P.coev).symm)
      (M.assocInvApp (M.tensorObj A P.left) P.right P.left ≫
        M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left) ≫
        M.assocApp A (M.tensorObj P.left P.right) P.left ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (M.rInv W ≫ M.tensorHom (𝟙 W) P.coev) (whiskerRightIso
      (whiskerRightIso (M.tensorHomIso (Iso.refl ι) (M.tensorIdIso P.right P.left).symm)
          (M.assocInvApp (M.tensorObj A P.left) P.right P.left) ≪≫
        M.assocInvNat ι (𝟙 P.right) (𝟙 P.left))
      (M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left) ≫
        M.assocApp A (M.tensorObj P.left P.right) P.left ≫
        M.tensorHom (𝟙 A) (M.tensorHom P.ev (𝟙 P.left)) ≫
        M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left))) ≪⊗≫
    whiskerLeftIso (M.rInv W ≫ M.tensorHom (𝟙 W) P.coev ≫ M.assocInvApp W P.right P.left ≫
        M.tensorHom (M.tensorHom ι (𝟙 P.right)) (𝟙 P.left) ≫
        M.tensorHom (M.assocApp A P.left P.right) (𝟙 P.left))
      (whiskerRightIso (M.assocNat (𝟙 A) P.ev (𝟙 P.left)).symm
        (M.tensorHom (𝟙 A) (M.tensorUnit.lApp P.left))) ≪⊗≫ Iso.refl _)

/-- A 1-morphism into `R ⊗ X`, for the right object `R` of a dual pair, is zero if its pairing
with the evaluation is zero. -/
theorem isZero_of_comp_evPath (P : M.DualPair) {X W : B} (ι : W ⟶ M.tensorObj P.right X)
    (h : IsZero (M.tensorHom (𝟙 P.left) ι ≫ evalPath M P X)) : IsZero ι := by
  have h1 : IsZero (coevalPath M P W ≫
      (M.tensorHom (𝟙 P.right) (M.tensorHom (𝟙 P.left) ι) ≫
        M.tensorHom (𝟙 P.right) (evalPath M P X))) :=
    isZero_comp_right k _ ((isZero_tensor_right hM (𝟙 P.right) h).of_iso (M.compLeftId _ _ _))
  refine h1.of_iso ((ρ_ ι).symm ≪≫ whiskerLeftIso ι (triangleRightApp M P X).symm ≪⊗≫
    whiskerRightIso (coevalPathSq M P ι) (M.tensorHom (𝟙 P.right) (evalPath M P X)) ≪⊗≫ Iso.refl _)

end HigherFusion

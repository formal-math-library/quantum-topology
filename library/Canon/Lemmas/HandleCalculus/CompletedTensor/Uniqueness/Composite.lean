/-
The comparison of two completed tensor products there and back.
-/
import Canon.Lemmas.HandleCalculus.CompletedTensor.Uniqueness.Homomorphism

/-!
# The comparison of two completed tensor products there and back

The comparison of a symmetric monoidal structure `V` by completed tensor products with another one,
followed by the comparison back, is a symmetric monoidal homomorphism from `V` to itself.  Its
cells, pasted as for any composite, respect the identifications of pure tensors.

## Main definitions

* `HandleCalculus.CompletedTensor.Uniqueness.backHom V V'`: its comparison of the products.
* `HandleCalculus.CompletedTensor.Uniqueness.backAssoc`, `backLeft`, `backRight`, `backBraid` (in
  the same namespace): its further cells.
-/

universe u

open CategoryTheory Bicategory TensorComparison SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HandleCalculus.CompletedTensor.Uniqueness

set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

variable {k : Type u} [Field k] (V V' : CompletedSymMonBicat k) {A B C : TwoVect.{u, u, u + 1} k}

variable (k) in
/-- The composite of the identity with itself. -/
abbrev idComp : TwoVect.{u, u, u + 1} k ⥤ᵖ TwoVect.{u, u, u + 1} k :=
  (Pseudofunctor.id (TwoVect.{u, u, u + 1} k)).comp (Pseudofunctor.id (TwoVect.{u, u, u + 1} k))

/-- The naturality of the comparison of the products there and back. -/
noncomputable def backNat {A' B' : TwoVect.{u, u, u + 1} k} (F : A ⟶ A') (G : B ⟶ B') :
    V.monoidal.tensorHom F G ≫ compare V V' A' B' ≫ compare V' V A' B' ≅
      (compare V V' A B ≫ compare V' V A B) ≫ V.monoidal.tensorHom F G :=
  pasteNat (compareNat V V' F G) ((Pseudofunctor.id (TwoVect.{u, u, u + 1} k)).mapSquare
    (p := V'.monoidal.tensorHom F G) (x' := compare V' V A' B') (x := compare V' V A B)
    (q := V.monoidal.tensorHom F G) (compareNat V' V F G))

/-- The comparison of the products there and back. -/
noncomputable def backHom : ((idComp k).prod (idComp k)).comp V.monoidal.tensor ⟶
    V.monoidal.tensor.comp (idComp k) where
  app p := compare V V' p.1 p.2 ≫ compare V' V p.1 p.2
  naturality f := backNat V V' f.1 f.2
  naturality_naturality := (compChi (chi V V') (chi V' V)).hom.naturality_naturality
  naturality_id := (compChi (chi V V') (chi V' V)).hom.naturality_id
  naturality_comp := (compChi (chi V V') (chi V' V)).hom.naturality_comp

variable (A B C) in
/-- The associativity cell of the comparison there and back. -/
noncomputable def backAssoc :
    V.monoidal.tensorHom (compare V V' A B ≫ compare V' V A B) (𝟙 C) ≫
        (compare V V' (V.monoidal.tensorObj A B) C ≫ compare V' V (V.monoidal.tensorObj A B) C) ≫
          V.monoidal.assocApp A B C ≅
      V.monoidal.assocApp A B C ≫
        V.monoidal.tensorHom (𝟙 A) (compare V V' B C ≫ compare V' V B C) ≫
          compare V V' A (V.monoidal.tensorObj B C) ≫ compare V' V A (V.monoidal.tensorObj B C) :=
  compOmega (chi V V') (chi V' V) (assocCell V V') (assocCell V' V) A B C

instance canonical_backAssoc (x : Ob A) (y : Ob B) (z : Ob C) :
    IsCanonical (V.box.pure (V.box.pure x y) z) (backAssoc V V' A B C).hom := by
  delta backAssoc compOmega chiApp chi Equivalence.mkOfAdjointifyCounit chiHom chiSource chiTarget
    Pseudofunctor.mapComp₃ Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id Prefunctor.id
    Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso Functor.mapIso
    PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

variable (A) in
/-- The left unit cell of the comparison there and back. -/
noncomputable def backLeft : V.monoidal.tensorUnit.lApp A ≅
    V.monoidal.tensorHom (compareUnit V V' ≫ compareUnit V' V) (𝟙 A) ≫
      (compare V V' V.monoidal.tensorUnit.unit A ≫ compare V' V V.monoidal.tensorUnit.unit A) ≫
        V.monoidal.tensorUnit.lApp A :=
  compGamma (U := V.monoidal.tensorUnit) (U' := V'.monoidal.tensorUnit)
    (U'' := V.monoidal.tensorUnit) (ιH := iota V V') (ιK := iota V' V) (chi V V') (chi V' V)
    (leftCell V V') (leftCell V' V) A

instance canonical_backLeft (x : Ob A) :
    IsCanonical (V.box.pure V.unitObj x) (backLeft V V' A).hom := by
  delta backLeft compGamma chiApp chi iota Equivalence.mkOfAdjointifyCounit chiHom chiSource
    chiTarget Pseudofunctor.mapComp₃ Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
    Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

variable (A) in
/-- The right unit cell of the comparison there and back. -/
noncomputable def backRight :
    V.monoidal.tensorHom (𝟙 A) (compareUnit V V' ≫ compareUnit V' V) ≫
        (compare V V' A V.monoidal.tensorUnit.unit ≫ compare V' V A V.monoidal.tensorUnit.unit) ≫
          V.monoidal.tensorUnit.rApp A ≅
      V.monoidal.tensorUnit.rApp A :=
  compDelta (U := V.monoidal.tensorUnit) (U' := V'.monoidal.tensorUnit)
    (U'' := V.monoidal.tensorUnit) (ιH := iota V V') (ιK := iota V' V) (chi V V') (chi V' V)
    (rightCell V V') (rightCell V' V) A

instance canonical_backRight (x : Ob A) :
    IsCanonical (V.box.pure x V.unitObj) (backRight V V' A).hom := by
  delta backRight compDelta chiApp chi iota Equivalence.mkOfAdjointifyCounit chiHom chiSource
    chiTarget Pseudofunctor.mapComp₃ Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
    Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

variable (A B) in
/-- The braiding cell of the comparison there and back. -/
noncomputable def backBraid :
    V.symmetric.braiding.bApp A B ≫ compare V V' B A ≫ compare V' V B A ≅
      (compare V V' A B ≫ compare V' V A B) ≫ V.symmetric.braiding.bApp A B :=
  compBraidCell (chi V V') (chi V' V) (braidCell V V') (braidCell V' V) A B

instance canonical_backBraid (x : Ob A) (y : Ob B) :
    IsCanonical (V.box.pure x y) (backBraid V V' A B).hom := by
  delta backBraid compBraidCell chiApp chi Equivalence.mkOfAdjointifyCounit chiHom chiSource
    chiTarget Pseudofunctor.mapSquare Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id
    Prefunctor.id Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp PrelaxFunctor.map₂Iso
    Functor.mapIso PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  infer_instance

end HandleCalculus.CompletedTensor.Uniqueness

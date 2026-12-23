/-
The naturality of a composite half-braiding of module endofunctors, at a 1-morphism.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitTensor

/-!
# The naturality of a composite half-braiding

A 1-morphism `h_X` of a half-braiding of module endofunctors is a transformation. At a 1-morphism of
the module 2-category, the naturality square of a composite half-braiding is pasted from those of
the factors, along the reading of the composite.

* `FurtherProofs.EmergentFermions.squareComm_readTensorFamily`: this comparison.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o o' p p' r r' : Q} {u : o ⟶ o'} {v : p ⟶ p'}
  {t : r ⟶ r'}

/-- Isomorphisms of the ends of two squares commute with the pasted squares. -/
theorem core_squareComp {x y : o ⟶ p} {x' y' : o' ⟶ p'} {z s : p ⟶ r} {z' s' : p' ⟶ r'}
    {n : u ≫ x' ≅ x ≫ v} {n' : u ≫ y' ≅ y ≫ v} {l : v ≫ z' ≅ z ≫ t} {l' : v ≫ s' ≅ s ≫ t}
    {e : x ≅ y} {e' : x' ≅ y'} {d : z ≅ s} {d' : z' ≅ s'} (h : SquareComm n n' e.hom e'.hom)
    (h' : SquareComm l l' d.hom d'.hom) :
    SquareComm (pasteNat n l) (pasteNat n' l') (readComp e d).hom (readComp e' d').hom :=
  (h.whiskerRight l).comp (h'.whiskerLeft n')

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' Y Y' : LinearModuleEnd k A}

/-- The naturality of an associator reads as an identity square. -/
theorem squareComm_readAssoc (X Y Z : LinearModuleEnd k A) {m m' : M} (u : m ⟶ m') :
    SquareComm (((tensorAssociator k A).assocApp X Y Z).hom.trans.naturality u)
      (idNat (X.1.map (Y.1.map (Z.1.map u)))) (readAssoc k A X Y Z m).hom
      (readAssoc k A X Y Z m').hom :=
  SquareComm.refl (B := M) (idNat (X.1.map (Y.1.map (Z.1.map u))))

/-- The naturality of `𝟙 ⊗ g` reads as the image of that of `g`. -/
theorem squareComm_readLeft (X : LinearModuleEnd k A) (g : Y ⟶ Y') {m m' : M} (u : m ⟶ m') :
    SquareComm (((tensorAssociator k A).tensorHom (𝟙 X) g).hom.trans.naturality u)
      (X.1.toPseudofunctor.mapSquare (g.hom.trans.naturality u)) (readLeft k A X g m).hom
      (readLeft k A X g m').hom :=
  SquareComm.rightUnitor_hom (C := M) (X.1.toPseudofunctor.mapSquare (g.hom.trans.naturality u))

/-- The naturality of `f ⊗ 𝟙` reads as that of `f`. -/
theorem squareComm_readRight (f : X ⟶ X') (Y : LinearModuleEnd k A) {m m' : M} (u : m ⟶ m') :
    SquareComm (((tensorAssociator k A).tensorHom f (𝟙 Y)).hom.trans.naturality u)
      (f.hom.trans.naturality (Y.1.map u)) (readRight k A f Y m).hom (readRight k A f Y m').hom :=
  ((SquareComm.mapId_hom (C := M) (D := M) X.1.toPseudofunctor (Y.1.map u)).whiskerRight _).comp
    (SquareComm.leftUnitor_hom (C := M) _)

/-- The naturality of an inverse associator reads as an identity square. -/
theorem squareComm_readAssocInv (X Y Z : LinearModuleEnd k A) {m m' : M} (u : m ⟶ m') :
    SquareComm (((tensorAssociator k A).assocInvApp X Y Z).hom.trans.naturality u)
      (idNat (X.1.map (Y.1.map (Z.1.map u)))) (readAssocInv k A X Y Z m).hom
      (readAssocInv k A X Y Z m').hom := by
  have h := SquareComm.inv (C := M) (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m')
    (((tensorAssociator k A).assocUnitIso X Y Z).hom.hom.1.as.naturality u)
  exact (SquareComm.leftUnitor_inv (C := M) _).comp
    ((SquareComm.whiskerRight (SquareComm.refl (B := M) _) _).comp h)

variable {a b : LinearModuleEnd k A} (h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)
  (g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b)

/-- **The naturality of a composite half-braiding** reads as pasted from those of the factors. -/
theorem squareComm_readTensorFamily (X : LinearModuleEnd k A) {m m' : M} (u : m ⟶ m') :
    SquareComm ((tensorFamily h g X).hom.trans.naturality u)
      (CategoryTheory.Bicategory.pasteNat (a.1.toPseudofunctor.mapSquare
        ((g X).hom.trans.naturality u)) ((h X).hom.trans.naturality (b.1.map u)))
      (readTensorFamily k A h g X m).hom (readTensorFamily k A h g X m').hom :=
  (core_squareComp (squareComm_readAssoc k A a b X u) (core_squareComp
    (squareComm_readLeft k A a (g X) u) (core_squareComp (squareComm_readAssocInv k A a X b u)
      (core_squareComp (squareComm_readRight k A (h X) b u)
        (squareComm_readAssoc k A X a b u))))).comp
    ((SquareComm.leftUnitor_hom (C := M) _).comp (SquareComm.whiskerLeft (C := M) _
      ((SquareComm.leftUnitor_hom (C := M) _).comp (SquareComm.rightUnitor_hom (C := M) _))))

end FurtherProofs.EmergentFermions

end

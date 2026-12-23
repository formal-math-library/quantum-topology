/-
Cubes between the two sides of the cocycle law.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Squares

/-!
# The cocycle law and pasted squares

Let `h` and `h'` be families of 1-morphisms that pass objects `a` and `a'`. A square over a
1-morphism `a ⟶ a'` at a tensor product is pasted from those at the factors when the monoidality
cells of `h` and `h'` commute with them. Both sides of the cocycle law commute with squares pasted
from three.

## Main definitions and results

* `FurtherProofs.EmergentFermions.BraidSquare`: the squares over a 1-morphism.
* `FurtherProofs.EmergentFermions.SquaresPaste`: the pasted squares.
* `FurtherProofs.EmergentFermions.squareComm_cocycleA` and
  `FurtherProofs.EmergentFermions.squareComm_cocycleB`: the cubes of the cocycle law.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D]

section Squares

variable {S : TensorAssociator D} {a a' : D} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {f : a ⟶ a'} {x y z x' y' z' : D}

/-- A square over a 1-morphism `f : a ⟶ a'` at a 1-morphism `p`. -/
abbrev BraidSquare (h : BraidFamily S a) (h' : BraidFamily S a') (f : a ⟶ a') (p : x ⟶ x') :=
  S.tensorHom f p ≫ h' x' ≅ h x ≫ S.tensorHom p f

/-- A square at a tensor product is pasted from those at the factors: the monoidality cells commute
with it. -/
def SquaresPaste (R : ∀ x y, MonoidalityCell S h x y) (R' : ∀ x y, MonoidalityCell S h' x y)
    {p : x ⟶ x'} {q : y ⟶ y'} (P : BraidSquare h h' f p) (Q : BraidSquare h h' f q)
    (PQ : BraidSquare h h' f (S.tensorHom p q)) : Prop :=
  SquareComm (pasteNat (S.assocNat f p q) (pasteNat PQ (S.assocNat p q f)))
    (pasteNat (S.tensorNat P (idNat q)) (pasteNat (S.assocNat p f q) (S.tensorNat (idNat p) Q)))
    (R x y).hom (R' x' y').hom

variable {p : x ⟶ x'} {q : y ⟶ y'} {t : z ⟶ z'}

/-- The square between the sources of the cocycle laws. -/
abbrev sourceSquare (PQT : BraidSquare h h' f (S.tensorHom (S.tensorHom p q) t)) :=
  pasteNat (S.tensorNat (S.assocNat f p q) (idNat t))
    (pasteNat (S.assocNat f (S.tensorHom p q) t)
      (pasteNat PQT
        (pasteNat (S.assocNat (S.tensorHom p q) t f) (S.assocNat p q (S.tensorHom t f)))))

/-- The square between the targets of the cocycle laws. -/
abbrev targetSquare (P : BraidSquare h h' f p) (QT : BraidSquare h h' f (S.tensorHom q t)) :=
  pasteNat (S.tensorNat (S.tensorNat P (idNat q)) (idNat t))
    (pasteNat (S.tensorNat (S.assocNat p f q) (idNat t))
      (pasteNat (S.assocNat p (S.tensorHom f q) t)
        (pasteNat (S.tensorNat (idNat p) (S.assocNat f q t))
          (pasteNat (S.tensorNat (idNat p) QT) (S.tensorNat (idNat p) (S.assocNat q t f))))))

variable {n : FamilySquares S h} {n' : FamilySquares S h'} {R : ∀ x y, MonoidalityCell S h x y}
  {R' : ∀ x y, MonoidalityCell S h' x y} (π : Pentagonator S) {P : BraidSquare h h' f p}
  {Q : BraidSquare h h' f q} {T : BraidSquare h h' f t}
  {PQ : BraidSquare h h' f (S.tensorHom p q)} {QT : BraidSquare h h' f (S.tensorHom q t)}
  {L : BraidSquare h h' f (S.tensorHom (S.tensorHom p q) t)}
  {K : BraidSquare h h' f (S.tensorHom p (S.tensorHom q t))}

/-- The first side of the cocycle law commutes with pasted squares. -/
theorem squareComm_cocycleA
    (hn : SquareComm (pasteNat L (S.tensorNat (S.assocNat p q t) (idNat f)))
      (pasteNat (S.tensorNat (idNat f) (S.assocNat p q t)) K) (n (S.assocApp x y z)).inv
      (n' (S.assocApp x' y' z')).inv) (hK : SquaresPaste R R' P QT K) :
    SquareComm (sourceSquare L) (targetSquare P QT) (cocycleA π n R x y z)
      (cocycleA π n' R' x' y' z') := by
  unfold SquaresPaste at hK
  simp only [cocycleA, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  repeat' first
    | simp only [Iso.refl_inv]
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.tensorIdIso_squareComm
    | with_reducible exact S.tensorIdIso_inv_squareComm
    | with_reducible exact S.assocNat_squareComm _ _ _
    | with_reducible exact S.assocNat_inv_squareComm _ _ _
    | with_reducible exact π.app_squareComm _ _ _ _
    | with_reducible exact π.app_inv_squareComm _ _ _ _
    | with_reducible exact hn
    | with_reducible exact hK
    | with_reducible apply S.tensorHomIso_squareComm
    | with_reducible apply S.tensorHomIso_inv_squareComm

/-- The second side of the cocycle law commutes with pasted squares. -/
theorem squareComm_cocycleB (hPQ : SquaresPaste R R' P Q PQ) (hQT : SquaresPaste R R' Q T QT)
    (hL : SquaresPaste R R' PQ T L) :
    SquareComm (sourceSquare L) (targetSquare P QT) (cocycleB π R x y z)
      (cocycleB π R' x' y' z') := by
  have hQT' := SquareComm.inv _ _ hQT
  unfold SquaresPaste at hPQ hL
  simp only [cocycleB, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, TensorAssociator.tensorRightIso3,
    TensorAssociator.tensorLeftIso3]
  repeat' first
    | simp only [Iso.refl_hom, Iso.symm_hom]
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.tensorIdIso_squareComm
    | with_reducible exact S.tensorIdIso_inv_squareComm
    | with_reducible exact S.tensorator_squareComm _ _ _ _
    | with_reducible exact S.tensorator_inv_squareComm _ _ _ _
    | with_reducible exact S.assocNat_squareComm _ _ _
    | with_reducible exact S.assocNat_inv_squareComm _ _ _
    | with_reducible exact π.app_squareComm _ _ _ _
    | with_reducible exact π.app_inv_squareComm _ _ _ _
    | with_reducible exact hPQ
    | with_reducible exact hL
    | with_reducible exact hQT'
    | with_reducible apply S.tensorHomIso_squareComm

end Squares

end FurtherProofs.EmergentFermions

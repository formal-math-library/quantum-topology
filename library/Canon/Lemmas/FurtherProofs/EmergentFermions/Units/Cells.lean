import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Natural

/-!
# The cells of a unit

Let `I` be a unit object with a left unitor `l` and a right unitor `r` for an associative tensor
product. The 2-unitors of a monoidal bicategory are three families of invertible 2-cells between
the unitors, and the unit equations say that the pentagonator with one argument `I` respects the
triangles that cancel `I`. Here the cells and the equations are single ones, and the middle cells
are formed for any 1-morphism `A ⊗ I ⟶ A`.

## Main definitions

* `FurtherProofs.EmergentFermions.LeftCell`, `FurtherProofs.EmergentFermions.MiddleCell`,
  `FurtherProofs.EmergentFermions.RightCell`: the cells.
* `FurtherProofs.EmergentFermions.LeftPrism`, `FurtherProofs.EmergentFermions.MiddlePrism`,
  `FurtherProofs.EmergentFermions.RightPrism`: the equations for `I` in the first, the second and
  the third place.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)

/-- The cells between the left unitor beside an object `A` and a 1-morphism `r : A ⊗ I ⟶ A`. -/
abbrev MiddleCell {A : M} (r : S.tensorObj A U.unit ⟶ A) (B : M) :=
  S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B) ≅ S.tensorHom r (𝟙 B)

/-- The cells between the left unitors of an object and of its product with another. -/
abbrev LeftCell (A B : M) :=
  S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B) ≅ S.tensorHom (U.lApp A) (𝟙 B)

/-- The cells between the right unitors of an object and of its product with another. -/
abbrev RightCell (A B : M) :=
  S.assocApp A B U.unit ≫ S.tensorHom (𝟙 A) (U.rApp B) ≅ U.rApp (S.tensorObj A B)

variable {U} (π : Pentagonator S)

/-- The unit equation for `A, I, C, D`. -/
def MiddlePrism {A C D : M} {r : S.tensorObj A U.unit ⟶ A} (x : MiddleCell U r C)
    (y : MiddleCell U r (S.tensorObj C D)) (n : LeftCell U C D) : Prop :=
  Respects
    (triComp (triPost (tensorTri S x (λ_ (𝟙 D))) (S.assocApp A C D))
      (triComp (S.assocNat (𝟙 A) (U.lApp C) (𝟙 D)).symm (tensorTri S (λ_ (𝟙 A)) n)))
    (triComp (firstNat S r C D).symm y) (π.app A U.unit C D).hom

/-- The unit equation for `I, B, C, D`. -/
def LeftPrism {B C D : M} (n : LeftCell U B C) (n' : LeftCell U (S.tensorObj B C) D)
    (n'' : LeftCell U B (S.tensorObj C D)) : Prop :=
  Respects
    (triComp (triPost (tensorTri S n (λ_ (𝟙 D))) (S.assocApp B C D))
      (triComp (triPost n' (S.assocApp B C D)) (U.lNat (S.assocApp B C D))))
    (triComp (firstNat S (U.lApp B) C D).symm n'') (π.app U.unit B C D).hom

/-- The unit equation for `A, B, I, D`. -/
def RightPrism {A B D : M} (ρ : RightCell U A B) (m : MiddleCell U (U.rApp B) D)
    (m' : MiddleCell U (U.rApp (S.tensorObj A B)) D) : Prop :=
  Respects
    (triComp (triPost (tensorTri S ρ (λ_ (𝟙 D))) (S.assocApp A B D))
      (triComp (S.assocNat (𝟙 A) (U.rApp B) (𝟙 D)).symm (tensorTri S (λ_ (𝟙 A)) m)))
    (triComp (triPost m' (S.assocApp A B D)) (lastNat S A B (U.lApp D)).symm)
    (π.app A B U.unit D).hom

/-- Middle cells at all objects `B`, for one object `A`, are natural in `B`. -/
def MiddleNatural {A : M} {r : S.tensorObj A U.unit ⟶ A} (m : ∀ B, MiddleCell U r B) : Prop :=
  ∀ {B B' : M} (f : B ⟶ B'),
    SquareComm (pasteNat (lastNat S A U.unit f) (S.tensorNat (idNat (𝟙 A)) (U.lNat f)))
      (S.tensorNat (idNat r).symm (idNat f)) (m B).hom (m B').hom

end FurtherProofs.EmergentFermions

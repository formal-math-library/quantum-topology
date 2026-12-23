/-
Trivialised double half-braidings of the images of a central homomorphism.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedTensor

/-!
# Trivialisations of a central homomorphism

Let `K : Z ⟶ C` be a central homomorphism and `Y` a half-braided object of `C`. A trivialisation of
`K` at `Y` consists of 2-isomorphisms of the centre between the double half-braidings of the images
`K b` with `Y` and identities, naturally in `b` and compatibly with tensor products.

* `FurtherProofs.EmergentFermions.Trivialisation`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}

/-- **Trivialised double half-braidings** of the images of a central homomorphism with a
half-braided object. -/
structure Trivialisation (K : CentralHomomorphism Br C) (Y : HalfBraided C) where
  /-- The trivialisations. -/
  iso (b : Z) : (K.halfBraiding b).app Y.obj ≫ Y.braiding.app (K.obj b) ≅ 𝟙 _
  /-- They are 2-morphisms of the centre. -/
  central (b : Z) : IsCentralTrivialisation (X := (toHalfBraided K).obj b) (Y := Y) (iso b)
  naturality {b b' : Z} (f : b ⟶ b') :
    SquareComm (pasteNat (K.cell f Y.obj) (Y.braiding.squares (K.map f))) (idNat _) (iso b).hom
      (iso b').hom
  /-- The trivialisation at a tensor product is pasted from those at the factors. -/
  tensor (b b' : Z) :
    ∃ T, IsTensorTrivialisation (W := (toHalfBraided K).obj b) (W' := (toHalfBraided K).obj b')
        (Y := Y) (iso b) (iso b') T ∧
      SquareComm (pasteNat (K.tensorLift b b' Y.obj) (Y.braiding.squares (K.χ.hom.app (b, b'))))
        (idNat _) T.hom (iso (MZ.tensorObj b b')).hom

end FurtherProofs.EmergentFermions

/-
Half-braidings that lie under half-braidings along a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image

/-!
# Half-braidings under half-braidings

Let `H` be a monoidal homomorphism and `t : z ⟶ H a` a 1-morphism, which need not be an equivalence.
The cells of a half-braiding of `z` lie under those of a half-braiding of `a` if there are squares
at the images of all objects with which they agree. The images of half-braidings along `H` are a
case in which `t` is an equivalence.

## Main definition

* `FurtherProofs.EmergentFermions.BraidingCells.Under`
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}

/-- The tensor product of two identities at the images of objects, as an end. -/
abbrev tensorIdEnd (H : MonoidalHomomorphismData U U') (x y : B) :
    S'.tensorObj (H.obj x) (H.obj y) ⟶ H.obj (S.tensorObj x y) :=
  H.tensorEnd (𝟙 (H.obj x)) (𝟙 (H.obj y))

/-- An end as a square over an identity. -/
def endSquare (H : MonoidalHomomorphismData U U') {z : D} {x : B} (i : z ⟶ H.obj x) :
    i ≫ 𝟙 (H.obj x) ≅ i ≫ H.map (𝟙 x) :=
  whiskerLeftIso i (H.mapId x).symm

/-- Squares at the images of all objects, with which the cells of two half-braidings agree. -/
structure BraidingCells.Under (H : MonoidalHomomorphismData U U') {a : B} {z : D}
    (X : BraidingCells S a) (Z : BraidingCells S' z) (t : z ⟶ H.obj a) where
  /-- The square at the image of an object. -/
  square (x : B) : Z.app (H.obj x) ≫ H.tensorEnd (𝟙 _) t ≅ H.tensorEnd t (𝟙 _) ≫ H.map (X.app x)
  /-- The square at the tensor product of two images. -/
  tensorSquare (x y : B) : Z.app (S'.tensorObj (H.obj x) (H.obj y)) ≫
      H.tensorEnd (tensorIdEnd H x y) t ≅
    H.tensorEnd t (tensorIdEnd H x y) ≫ H.map (X.app (S.tensorObj x y))
  natural {x y : B} (g : x ⟶ y) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver t) (idNat (H.map g))) (square y))
      (H.toPseudofunctor.compOver (square x)
        (H.tensorSquare (idNat (H.map g)) (H.toPseudofunctor.idOver t)))
      (Z.squares (H.map g)).hom (X.squares g).hom
  natural_tensor (x y : B) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver t) (endSquare H (tensorIdEnd H x y)))
        (square (S.tensorObj x y)))
      (H.toPseudofunctor.compOver (tensorSquare x y)
        (H.tensorSquare (endSquare H (tensorIdEnd H x y)) (H.toPseudofunctor.idOver t)))
      (Z.squares (tensorIdEnd H x y)).hom (X.squares (𝟙 (S.tensorObj x y))).hom
  monoidal (x y : B) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt t (𝟙 _) (𝟙 _))
        (H.toPseudofunctor.compOver (tensorSquare x y) (H.ωSquareAt (𝟙 _) (𝟙 _) t)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (square x) (H.toPseudofunctor.idOver (𝟙 (H.obj y))))
        (H.toPseudofunctor.compOver (H.ωSquareAt (𝟙 _) t (𝟙 _))
          (H.tensorSquare (H.toPseudofunctor.idOver (𝟙 (H.obj x))) (square y))))
      (Z.monoidality _ _).hom (X.monoidality x y).hom

/-- An image lies under the original half-braiding. -/
def BraidingCells.Under.ofNatural {H : MonoidalHomomorphismData U U'} {a : B} {z : D}
    {X : BraidingCells S a} {Z : BraidingCells S' z} {t : z ⟶ H.obj a}
    {sq : BraidSquares H t X.app Z.app} (hn : SquaresNatural sq X.squares Z.squares)
    (hm : SquaresMonoidal sq X.monoidality Z.monoidality) : X.Under H Z t where
  square _ := sq (𝟙 _)
  tensorSquare x y := sq (tensorIdEnd H x y)
  natural _ := hn _ _ (.id _) _
  natural_tensor _ _ := hn _ _ (isEquivalence_tensorEnd (.id _) (.id _)) _
  monoidal _ _ := hm _ _ (.id _) (.id _)

end FurtherProofs.EmergentFermions

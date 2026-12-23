/-
Half-braidings of images over one another along a monoidal homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorOver

/-!
# Half-braidings of images over one another

Let `H : Z ⟶ C` and `K : Z ⟶ D` be central homomorphisms and `Φ : C ⟶ D` homomorphism data under
`Z`. We collect the squares that put the half-braiding of `K a` over that of `H a`.

* `FurtherProofs.EmergentFermions.BraidingOver`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}
  {H : CentralHomomorphism Br C} {K : CentralHomomorphism Br MD}
  {Φ : MonoidalHomomorphismData C.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp Φ.toPseudofunctor}

/-- Squares that put the half-braiding of the image of `a` under `K` over that under `H`, and agree
with the braidings at images. -/
structure BraidingOver (T : TensorOver (Descent.hom H) (Descent.hom K) Φ τ) (a : Z) where
  /-- The squares. -/
  square : BraidSquares Φ (τ.app a) (H.halfBraiding a).app (K.halfBraiding a).app
  natural : SquaresNatural square (H.halfBraiding a).squares (K.halfBraiding a).squares
  monoidal : SquaresMonoidal square (H.halfBraiding a).monoidality (K.halfBraiding a).monoidality
  over_u (b : Z) : Φ.toPseudofunctor.OverCell
    (Φ.toPseudofunctor.compOver (square (τ.app b)) (T.square b a))
    (Φ.toPseudofunctor.compOver (T.square a b) (τ.naturality (Br.braiding.bApp a b)))
    (K.u a b).hom (H.u a b).hom

end FurtherProofs.EmergentFermions

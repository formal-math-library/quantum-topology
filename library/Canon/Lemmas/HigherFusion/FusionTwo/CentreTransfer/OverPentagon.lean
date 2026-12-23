/-
The pentagon isomorphisms of the centre over the same isomorphisms.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.OverInterchange

/-!
# Pentagon isomorphisms over pentagon isomorphisms

Along homomorphism data with (HTA1) the two isomorphisms that the pentagonator gives between
paths with an inverse associator lie over one another.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  {p q r s : M'} {P Q R T : M}
  (i : p ⟶ H.obj P) (j : q ⟶ H.obj Q) (k : r ⟶ H.obj R) (l : s ⟶ H.obj T)

/-- The isomorphism of the two paths with an inverse associator on the left lies over it. -/
theorem overCell_pentagonLeftIso (hH : H.HTA1 MB MB') :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (ωInvSquareAt i j k) (H.toPseudofunctor.idOver l))
        (H.ωSquareAt (H.tensorEnd i j) k l))
      (H.toPseudofunctor.compOver (H.ωSquareAt i (H.tensorEnd j k) l)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.toPseudofunctor.idOver i) (H.ωSquareAt j k l))
          (ωInvSquareAt i j (H.tensorEnd k l))))
      (pentagonLeftIso MB'.pentagonator p q r s).hom
      (pentagonLeftIso MB.pentagonator P Q R T).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp (overCell_assocUnit.whiskerLeft _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonator hH _ _ _ _).inv.whiskerLeft _).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_whiskerTensorRight l overCell_assocCounit.inv).inv.whiskerRight _) <|
    Pseudofunctor.OverCell.refl _

/-- The isomorphism of the two paths with an inverse associator on the right lies over it. -/
theorem overCell_pentagonRightIso (hH : H.HTA1 MB MB') :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt i j (H.tensorEnd k l))
        (H.tensorSquare (H.toPseudofunctor.idOver i) (ωInvSquareAt j k l)))
      (H.toPseudofunctor.compOver (ωInvSquareAt (H.tensorEnd i j) k l)
        (H.toPseudofunctor.compOver
          (H.tensorSquare (H.ωSquareAt i j k) (H.toPseudofunctor.idOver l))
          (H.ωSquareAt i (H.tensorEnd j k) l)))
      (pentagonRightIso MB'.pentagonator p q r s).hom
      (pentagonRightIso MB.pentagonator P Q R T).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (Pseudofunctor.OverCell.refl _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp (overCell_assocCounit.inv.whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      (((overCell_pentagonator hH _ _ _ _).inv.whiskerLeft _).whiskerRight _) <|
    Pseudofunctor.OverCell.bicategoricalIsoComp
      ((overCell_whiskerTensorLeft i overCell_assocUnit).inv.whiskerLeft _) <|
    Pseudofunctor.OverCell.refl _

end HigherFusion

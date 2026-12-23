/-
Half-braidings pushed forward along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverLaws
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PushSquares

/-!
# The half-braiding under a half-braiding

The monoidality cells of a half-braiding have unique cells under them at the chosen ends.  By
naturality they lie under one another at all equivalences, so the laws pass to the braidings
under a half-braiding (`pushHalfBraiding`, `squaresMonoidal_push`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id M'))
  {P : M'} {X : M} {e : P ⟶ H.obj X} (he : Bicategory.IsEquivalence e)
  (k : TwoHalfBraiding MB X)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
include he in
/-- The end at the target of a monoidality cell is an equivalence. -/
theorem isEquivalence_monoidalityTargetEnd {z w : M'} {x y : M} {i : z ⟶ H.obj x}
    {j : w ⟶ H.obj y} (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j) :
    Bicategory.IsEquivalence (H.tensorEnd i (H.tensorEnd j e)) :=
  isEquivalence_tensorEnd hi (isEquivalence_tensorEnd hj he)

/-- The monoidality cell under that of a half-braiding at two chosen objects. -/
def pushMonoidality (z w : M') :
    MonoidalityCell MB'.toTensorAssociator (pushApp E he k) z w :=
  Pseudofunctor.under₂Iso
    (isEquivalence_monoidalityTargetEnd he (E.isEquivalence z) (E.isEquivalence w))
    (monoidalitySourceOver (pushSquare E he k) (E.app z) (E.app w))
    (monoidalityTargetOver (pushSquare E he k) (E.app z) (E.app w))
    (k.monoidality (E.obj z) (E.obj w))

/-- The monoidality cell lies under that of the half-braiding. -/
theorem overCell_pushMonoidality (z w : M') :
    H.toPseudofunctor.OverCell
      (monoidalitySourceOver (pushSquare E he k) (E.app z) (E.app w))
      (monoidalityTargetOver (pushSquare E he k) (E.app z) (E.app w))
      (pushMonoidality E he k z w).hom (k.monoidality (E.obj z) (E.obj w)).hom :=
  Pseudofunctor.overCell_under₂
    (isEquivalence_monoidalityTargetEnd he (E.isEquivalence z) (E.isEquivalence w)) _ _ _

/-- The monoidality cells under those of a half-braiding are natural. -/
theorem pushMonoidality_naturality {z w z' w' : M'} (u : z ⟶ z') (v : w ⟶ w') :
    MB'.tensorHom (MB'.tensorHom (𝟙 P) u) v ◁ (pushMonoidality E he k z' w').hom ≫
        (pasteNat (MB'.tensorNat (pushNat E he k u) (idNat v))
          (pasteNat (MB'.assocNat u (𝟙 P) v)
            (MB'.tensorNat (idNat u) (pushNat E he k v)))).hom =
      (pasteNat (MB'.assocNat (𝟙 P) u v)
          (pasteNat (pushNat E he k (MB'.tensorHom u v)) (MB'.assocNat u v (𝟙 P)))).hom ≫
        (pushMonoidality E he k z w).hom ▷ MB'.tensorHom u (MB'.tensorHom v (𝟙 P)) :=
  Pseudofunctor.OverCell.unique_under
    (isEquivalence_monoidalityTargetEnd he (E.isEquivalence z') (E.isEquivalence w'))
    (overCell_monoidalityNatLeft (squaresNatural_push E he k) (E.square u) (E.square v)
      (overCell_pushMonoidality E he k z' w') (E.isEquivalence z) (E.isEquivalence w))
    (overCell_monoidalityNatRight (squaresNatural_push E he k) (E.square u) (E.square v)
      (overCell_pushMonoidality E he k z w) (E.isEquivalence z) (E.isEquivalence w))
    (k.monoidality_naturality (E.liftMap u) (E.liftMap v))

/-- The monoidality cells lie under those of the half-braiding at all equivalences. -/
theorem squaresMonoidal_push :
    SquaresMonoidal (pushSquare E he k) k.monoidality (pushMonoidality E he k) := by
  intro z w x y i j hi hj
  have hij := isEquivalence_monoidalityTargetEnd he hi hj
  let R := Pseudofunctor.under₂Iso hij (monoidalitySourceOver (pushSquare E he k) i j)
    (monoidalityTargetOver (pushSquare E he k) i j) (k.monoidality x y)
  have hR : H.toPseudofunctor.OverCell (monoidalitySourceOver (pushSquare E he k) i j)
      (monoidalityTargetOver (pushSquare E he k) i j) R.hom (k.monoidality x y).hom :=
    Pseudofunctor.overCell_under₂ hij _ _ _
  have e₁ := Pseudofunctor.OverCell.unique_under hij
    (overCell_monoidalityNatLeft (squaresNatural_push E he k) (transitionSquare E i)
      (transitionSquare E j) hR (E.isEquivalence z) (E.isEquivalence w))
    (overCell_monoidalityNatRight (squaresNatural_push E he k) (transitionSquare E i)
      (transitionSquare E j) (overCell_pushMonoidality E he k z w) (E.isEquivalence z)
      (E.isEquivalence w))
    (k.monoidality_naturality _ _)
  have e₂ := (cancel_mono _).1 (e₁.trans (pushMonoidality_naturality E he k (𝟙 z) (𝟙 w)).symm)
  have e₃ : R.hom = (pushMonoidality E he k z w).hom :=
    SymBicatGeneral.whiskerLeft_injective_of_isEquivalence
      (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator
        (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator (isEquivalence_id P)
          (isEquivalence_id z))
        (isEquivalence_id w)) _ _ e₂
  exact e₃ ▸ hR

/-- The half-braiding under a half-braiding. -/
def pushHalfBraiding (hH : H.HTA1 MB MB') : TwoHalfBraiding MB' P where
  braid := pushBraid E he k
  isEquivalence z :=
    have hz := isEquivalence_pushApp E he k z
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit hz.choose_spec.1.some hz.choose_spec.2.some, rfl⟩
  monoidality := pushMonoidality E he k
  monoidality_naturality u v := pushMonoidality_naturality E he k u v
  cocycle z w r :=
    Pseudofunctor.OverCell.unique_under
      (isEquivalence_tensorEnd (E.isEquivalence z)
        (isEquivalence_tensorEnd (E.isEquivalence w) (isEquivalence_tensorEnd (E.isEquivalence r) he)))
      (overCell_cocycleA hH (squaresMonoidal_push E he k) (E.isEquivalence z) (E.isEquivalence w)
        (E.isEquivalence r) (squaresNatural_push E he k))
      (overCell_cocycleB hH (squaresMonoidal_push E he k) (E.isEquivalence z) (E.isEquivalence w)
        (E.isEquivalence r))
      (k.cocycle _ _ _)

end HigherFusion

end

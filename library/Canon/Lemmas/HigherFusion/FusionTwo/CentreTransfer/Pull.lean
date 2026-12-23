/-
Half-braidings pulled back along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PullBraiding
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverLaws

/-!
# The half-braiding over a half-braiding

The monoidality cells of a half-braiding have unique cells over them at identity ends.  By
naturality they lie over one another at all equivalences, so the laws pass to the pulled back
braidings (`pullHalfBraiding`, `squaresMonoidal_pull`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

/-- An identity 1-cell is an equivalence. -/
theorem isEquivalence_id (a : M) : Bicategory.IsEquivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨(λ_ (𝟙 a)).symm⟩, ⟨λ_ (𝟙 a)⟩⟩

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {P : M'} {X : M} {e : P ⟶ H.obj X} (he : Bicategory.IsEquivalence e)
  (h : TwoHalfBraiding MB' P)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
include he in
/-- The end at the source of a monoidality cell is an equivalence. -/
theorem isEquivalence_monoidalityEnd {z w : M'} {x y : M} {i : z ⟶ H.obj x} {j : w ⟶ H.obj y}
    (hi : Bicategory.IsEquivalence i) (hj : Bicategory.IsEquivalence j) :
    Bicategory.IsEquivalence (H.tensorEnd (H.tensorEnd e i) j) :=
  isEquivalence_tensorEnd (isEquivalence_tensorEnd he hi) hj

/-- The monoidality cell over that of a half-braiding at two images. -/
def pullMonoidality (x y : M) : MonoidalityCell MB.toTensorAssociator (pullApp he h) x y :=
  H.toPseudofunctor.reflect₂Iso
    (isEquivalence_monoidalityEnd he (isEquivalence_id (H.obj x)) (isEquivalence_id (H.obj y)))
    (monoidalitySourceOver (pullSquare he h) (𝟙 (H.obj x)) (𝟙 (H.obj y)))
    (monoidalityTargetOver (pullSquare he h) (𝟙 (H.obj x)) (𝟙 (H.obj y)))
    (h.monoidality (H.obj x) (H.obj y))

/-- The monoidality cell lies over that of the half-braiding. -/
theorem overCell_pullMonoidality (x y : M) :
    H.toPseudofunctor.OverCell
      (monoidalitySourceOver (pullSquare he h) (𝟙 (H.obj x)) (𝟙 (H.obj y)))
      (monoidalityTargetOver (pullSquare he h) (𝟙 (H.obj x)) (𝟙 (H.obj y)))
      (h.monoidality (H.obj x) (H.obj y)).hom (pullMonoidality he h x y).hom :=
  H.toPseudofunctor.overCell_reflect₂
    (isEquivalence_monoidalityEnd he (isEquivalence_id (H.obj x)) (isEquivalence_id (H.obj y)))
    _ _ _

/-- The monoidality cells over those of a half-braiding are natural. -/
theorem pullMonoidality_naturality {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y') :
    MB.tensorHom (MB.tensorHom (𝟙 X) g) g' ◁ (pullMonoidality he h x' y').hom ≫
        (pasteNat (MB.tensorNat (pullNat he h g) (idNat g'))
          (pasteNat (MB.assocNat g (𝟙 X) g')
            (MB.tensorNat (idNat g) (pullNat he h g')))).hom =
      (pasteNat (MB.assocNat (𝟙 X) g g')
          (pasteNat (pullNat he h (MB.tensorHom g g')) (MB.assocNat g g' (𝟙 X)))).hom ≫
        (pullMonoidality he h x y).hom ▷ MB.tensorHom g (MB.tensorHom g' (𝟙 X)) :=
  Pseudofunctor.OverCell.unique
    (isEquivalence_monoidalityEnd he (isEquivalence_id _) (isEquivalence_id _))
    (overCell_monoidalityNatLeft (squaresNatural_pull he h) (idNat (H.map g)) (idNat (H.map g'))
      (overCell_pullMonoidality he h x' y') (isEquivalence_id _) (isEquivalence_id _))
    (overCell_monoidalityNatRight (squaresNatural_pull he h) (idNat (H.map g)) (idNat (H.map g'))
      (overCell_pullMonoidality he h x y) (isEquivalence_id _) (isEquivalence_id _))
    (h.monoidality_naturality (H.map g) (H.map g'))

/-- The monoidality cells lie over those of the half-braiding at all equivalences. -/
theorem squaresMonoidal_pull :
    SquaresMonoidal (pullSquare he h) (pullMonoidality he h) h.monoidality := by
  intro z w x y i j hi hj
  have hij := isEquivalence_monoidalityEnd he hi hj
  let R := H.toPseudofunctor.reflect₂Iso hij (monoidalitySourceOver (pullSquare he h) i j)
    (monoidalityTargetOver (pullSquare he h) i j) (h.monoidality z w)
  have hR : H.toPseudofunctor.OverCell (monoidalitySourceOver (pullSquare he h) i j)
      (monoidalityTargetOver (pullSquare he h) i j) (h.monoidality z w).hom R.hom :=
    H.toPseudofunctor.overCell_reflect₂ hij _ _ _
  let n : i ≫ 𝟙 (H.obj x) ≅ i ≫ H.map (𝟙 x) := whiskerLeftIso i (H.mapId x).symm
  let m : j ≫ 𝟙 (H.obj y) ≅ j ≫ H.map (𝟙 y) := whiskerLeftIso j (H.mapId y).symm
  have e₁ := Pseudofunctor.OverCell.unique hij
    (overCell_monoidalityNatLeft (squaresNatural_pull he h) n m
      (overCell_pullMonoidality he h x y) hi hj)
    (overCell_monoidalityNatRight (squaresNatural_pull he h) n m hR hi hj)
    (h.monoidality_naturality i j)
  have e₂ := (cancel_epi _).1 (e₁.symm.trans (pullMonoidality_naturality he h (𝟙 x) (𝟙 y)))
  have e₃ : R.hom = (pullMonoidality he h x y).hom := eq_of_whiskerRight
    (ρ_ _ ≪≫ MB.tensorHomIso (Iso.refl (𝟙 x)) (MB.tensorIdIso y X) ≪≫
      MB.tensorIdIso x (MB.tensorObj y X) :
      MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 y) (𝟙 X)) ≫ 𝟙 _ ≅ 𝟙 _) e₂
  exact e₃ ▸ hR

/-- The half-braiding over a half-braiding. -/
def pullHalfBraiding (hH : H.HTA1 MB MB') : TwoHalfBraiding MB X where
  braid := pullBraid he h
  isEquivalence x :=
    have hx := isEquivalence_pullApp he h x
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit hx.choose_spec.1.some hx.choose_spec.2.some, rfl⟩
  monoidality := pullMonoidality he h
  monoidality_naturality g g' := pullMonoidality_naturality he h g g'
  cocycle x y z :=
    Pseudofunctor.OverCell.unique
      (isEquivalence_monoidalityEnd
        (isEquivalence_tensorEnd he (isEquivalence_id (H.obj x)))
        (isEquivalence_id (H.obj y)) (isEquivalence_id (H.obj z)))
      (overCell_cocycleA hH (squaresMonoidal_pull he h) (isEquivalence_id _) (isEquivalence_id _)
        (isEquivalence_id _) (squaresNatural_pull he h))
      (overCell_cocycleB hH (squaresMonoidal_pull he h) (isEquivalence_id _) (isEquivalence_id _)
        (isEquivalence_id _))
      (h.cocycle _ _ _)

end HigherFusion

end

/-
In a bicategory with a braiding the interchange of endomorphisms of the unit is a symmetry.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.HigherFusion.FusionTwo.MultiplicationSymmetry
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap

/-!
# The endomorphisms of the unit of a braided monoidal bicategory are symmetric

A braiding `b` carries the multiplication `(f, g) ↦ f ⊗ g` on the endomorphisms of the unit to the
opposite one, up to conjugation by the invertible endomorphism that `b` gives at `(I, I)`. So the
braiding by interchange squares to the identity.

## Main results

* `HigherFusion.UnitBraiding.endSwap_endSwap`: the interchange squares to the identity.
* `HigherFusion.UnitBraiding.endSwapSymmetric`: the symmetric category of endomorphisms of `I`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.UnitBraiding

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  (β : Braiding S)

/-- The endomorphism of `I` given by the braiding at `(I, I)`. -/
abbrev unitBraidingEnd : EndMonoidal U.unit :=
  (unitEquivalence U).endFunctor.obj (β.bApp U.unit U.unit)

/-- The naturality of the braiding at a pair of endomorphisms of `I`, carried to `I`. -/
def mulCommIso (p : EndMonoidal U.unit × EndMonoidal U.unit) :
    MonoidalCategoryStruct.tensorObj ((mulFunctor U).obj p) (unitBraidingEnd U β) ≅
      MonoidalCategoryStruct.tensorObj (unitBraidingEnd U β) ((mulFunctor U).obj (p.2, p.1)) :=
  Functor.Monoidal.μIso (unitEquivalence U).endFunctor (S.tensorHom p.1 p.2)
      (β.bApp U.unit U.unit) ≪≫
    (unitEquivalence U).endFunctor.mapIso (β.bNat p.1 p.2) ≪≫
    (Functor.Monoidal.μIso (unitEquivalence U).endFunctor (β.bApp U.unit U.unit)
      (S.tensorHom p.2 p.1)).symm

/-- `mulCommIso` is natural. -/
theorem mulCommIso_naturality {p q : EndMonoidal U.unit × EndMonoidal U.unit} (η : p ⟶ q) :
    MonoidalCategoryStruct.whiskerRight ((mulFunctor U).map η) (unitBraidingEnd U β) ≫
        (mulCommIso U β q).hom =
      (mulCommIso U β p).hom ≫ MonoidalCategoryStruct.whiskerLeft (unitBraidingEnd U β)
        ((mulFunctor U).map (X := (p.2, p.1)) (Y := (q.2, q.1)) (η.2 ×ₘ η.1)) := by
  let E := (unitEquivalence U).endFunctor
  have h : S.tensor.map₂ (η.1 ×ₘ η.2) ▷ β.bApp U.unit U.unit ≫ (β.bNat q.1 q.2).hom =
      (β.bNat p.1 p.2).hom ≫ β.bApp U.unit U.unit ◁ S.tensor.map₂ (η.2 ×ₘ η.1) :=
    β.hom.naturality_naturality (f := p.1 ×ₘ p.2) (g := q.1 ×ₘ q.2) (η.1 ×ₘ η.2)
  change MonoidalCategoryStruct.whiskerRight (E.map (S.tensor.map₂ (η.1 ×ₘ η.2)))
        (E.obj (β.bApp U.unit U.unit)) ≫
      Functor.LaxMonoidal.μ E _ _ ≫ E.map (β.bNat q.1 q.2).hom ≫ Functor.OplaxMonoidal.δ E _ _ =
    (Functor.LaxMonoidal.μ E _ _ ≫ E.map (β.bNat p.1 p.2).hom ≫
      Functor.OplaxMonoidal.δ E _ _) ≫
      MonoidalCategoryStruct.whiskerLeft (E.obj (β.bApp U.unit U.unit))
        (E.map (S.tensor.map₂ (η.2 ×ₘ η.1)))
  rw [Category.assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← E.map_comp_assoc, Functor.OplaxMonoidal.δ_natural_right, ← E.map_comp_assoc]
  exact congrArg (fun n => _ ≫ E.map n ≫ _) h

/-- The composition constraint of the tensor product followed by the image of an identity. -/
abbrev tensorConstraint (p q : EndMonoidal U.unit × EndMonoidal U.unit) :
    S.tensorHom p.1 p.2 ≫ S.tensorHom q.1 q.2 ⟶ S.tensorHom (p.1 ≫ q.1) (p.2 ≫ q.2) :=
  (S.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv

/-- The naturality of the braiding at a composite is pasted from those of the factors. -/
theorem bNat_comp (p q : EndMonoidal U.unit × EndMonoidal U.unit) :
    tensorConstraint U p q ▷ β.bApp U.unit U.unit ≫ (β.bNat (p.1 ≫ q.1) (p.2 ≫ q.2)).hom =
      ((α_ _ _ _).hom ≫ S.tensorHom p.1 p.2 ◁ (β.bNat q.1 q.2).hom ≫ (α_ _ _ _).inv ≫
          (β.bNat p.1 p.2).hom ▷ S.tensorHom q.2 q.1 ≫ (α_ _ _ _).hom) ≫
        β.bApp U.unit U.unit ◁ tensorConstraint U (p.2, p.1) (q.2, q.1) := by
  have h : (β.bNat (p.1 ≫ q.1) (p.2 ≫ q.2)).hom ≫ β.bApp U.unit U.unit ◁
        (S.tensor.map₂ (𝟙 ((p.2 ×ₘ p.1) ≫ (q.2 ×ₘ q.1))) ≫
          (S.tensor.mapComp (p.2 ×ₘ p.1) (q.2 ×ₘ q.1)).hom) =
      (S.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).hom ▷ β.bApp U.unit U.unit ≫
        (α_ _ _ _).hom ≫ S.tensorHom p.1 p.2 ◁ (β.bNat q.1 q.2).hom ≫ (α_ _ _ _).inv ≫
          (β.bNat p.1 p.2).hom ▷ S.tensorHom q.2 q.1 ≫ (α_ _ _ _).hom :=
    β.hom.naturality_comp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)
  erw [S.tensor.map₂_id, Category.id_comp] at h
  have h' := (S.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ▷ β.bApp U.unit U.unit ≫= h =≫
    β.bApp U.unit U.unit ◁ (S.tensor.mapComp (p.2 ×ₘ p.1) (q.2 ×ₘ q.1)).inv
  simpa [tensorConstraint] using h'

/-- `mulCommIso` is compatible with the tensor product of pairs. -/
theorem mulCommIso_comp (p q : EndMonoidal U.unit × EndMonoidal U.unit) :
    MonoidalCategoryStruct.whiskerRight (Functor.LaxMonoidal.μ (mulFunctor U) p q)
          (unitBraidingEnd U β) ≫
        (mulCommIso U β (MonoidalCategoryStruct.tensorObj p q)).hom =
      Multiplication.paste (mulCommIso U β p).hom (mulCommIso U β q).hom ≫
        MonoidalCategoryStruct.whiskerLeft (unitBraidingEnd U β)
          (Functor.LaxMonoidal.μ (mulFunctor U) (p.2, p.1) (q.2, q.1)) := by
  have hμ : ∀ p q : EndMonoidal U.unit × EndMonoidal U.unit,
      Functor.LaxMonoidal.μ (mulFunctor U) p q =
        Functor.LaxMonoidal.μ (unitEquivalence U).endFunctor (S.tensorHom p.1 p.2)
            (S.tensorHom q.1 q.2) ≫
          (unitEquivalence U).endFunctor.map (tensorConstraint U p q) := fun p q => by
    have := mul_μ U p q (h := (p.1 ≫ q.1) ×ₘ (p.2 ≫ q.2)) (𝟙 _)
    erw [S.tensor.map₂_id, Category.comp_id] at this
    exact ((congrArg (_ ≫ ·) ((mulFunctor U).map_id _)).trans (Category.comp_id _)).symm.trans this
  rw [hμ, hμ]
  exact Multiplication.map_paste (unitEquivalence U).endFunctor (tensorConstraint U p q)
    (tensorConstraint U (p.2, p.1) (q.2, q.1)) (bNat_comp U β p q)

/-- The endomorphism given by the braiding is invertible. -/
theorem isEquivalence_tensorLeft_unitBraidingEnd :
    (MonoidalCategory.tensorLeft (unitBraidingEnd U β)).IsEquivalence :=
  let E := (unitEquivalence U).endFunctor
  let a := β.bApp U.unit U.unit
  let a' := β.bInvApp U.unit U.unit
  let u : a ≫ a' ≅ 𝟙 _ :=
    { hom := β.unit.inv.as.app (U.unit, U.unit)
      inv := β.unit.hom.as.app (U.unit, U.unit)
      hom_inv_id := congrArg (fun m => m.as.app (U.unit, U.unit)) β.unit.inv_hom_id
      inv_hom_id := congrArg (fun m => m.as.app (U.unit, U.unit)) β.unit.hom_inv_id }
  Multiplication.isEquivalence_tensorLeft (κ' := E.obj a')
    (Functor.Monoidal.μIso E a' a ≪≫ E.mapIso (β.bCounitIso U.unit U.unit) ≪≫
      (Functor.Monoidal.εIso E).symm)
    (Functor.Monoidal.μIso E a a' ≪≫ E.mapIso u ≪≫ (Functor.Monoidal.εIso E).symm)

include β in
/-- **In the presence of a braiding the interchange squares to the identity.** -/
theorem endSwap_endSwap (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : EndMonoidal U.unit) :
    (U.endSwap θ f g).hom ≫ (U.endSwap θ g f).hom = 𝟙 (f ≫ g) :=
  letI := endSwapBraided U θ
  have := isEquivalence_tensorLeft_unitBraidingEnd U β
  Multiplication.braiding_symm (mulFunctor U) (mulCommIso U β) (mulCommIso_naturality U β)
    (mulCommIso_comp U β) (mulLeftIso U) (mulRightIso U θ) (mulUnit_endSwap U θ) f g

/-- The endomorphisms of the unit, symmetric by interchange. -/
@[reducible]
def endSwapSymmetric (β : Braiding S) (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    SymmetricCategory (EndMonoidal U.unit) :=
  letI := endSwapBraided U θ
  { symmetry := fun f g => endSwap_endSwap U β θ f g }

end HigherFusion.UnitBraiding

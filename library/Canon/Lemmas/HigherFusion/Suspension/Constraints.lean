/-
The constraint cells of the multiplication as a comparison of tensor products.
-/
import Canon.Lemmas.HigherFusion.Suspension.UnitCells

/-!
# The constraint cells of the comparison of products

The point of the delooping of a braided category `B` goes to the regular module category, whose
multiplication compares the product of the values with the value of the product. Its associativity
and unit cells are formed from those of the multiplication and from the identification of
`a ↦ a ⊗ 1` with the identity, and are read at the pure objects.

## Main definitions

* `HigherFusion.Suspension.omegaCell`, `HigherFusion.Suspension.gammaCell`,
  `HigherFusion.Suspension.deltaCell`: the cells, with values `hasValue_omegaCell`,
  `hasValue_gammaCell` and `hasValue_deltaCell`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ] (P : Products.{w, v, u} k Bᴹᵒᵖ)

/-- The associativity cell, from `χ ⊠ 1, χ, (- ⊗ 1)` to `a, 1 ⊠ χ, χ`. -/
def omegaCell :
    P.tensorHom (chosenMulHom P).hom (𝟙 (regularObj k B)) ≫ (chosenMulHom P).hom ≫
        actByHom (k := k) (𝟙_ B) ≅
      P.assocHom (regularObj k B) (regularObj k B) (regularObj k B) ≫
        P.tensorHom (𝟙 (regularObj k B)) (chosenMulHom P).hom ≫ (chosenMulHom P).hom :=
  whiskerLeftIso _ (whiskerLeftIso _ (mulLeftOne (A := Bᴹᵒᵖ) k) ≪≫ Bicategory.rightUnitor _) ≪≫
    mulHomAssoc (chosenMulHom P)

/-- The left unit cell, from the left unitor to `1 ⊠ 1, χ, (- ⊗ 1)`. -/
def gammaCell : P.leftHom (regularObj k B) ≅
    P.tensorHom (𝟙 (regularObj k B)) (𝟙 (regularObj k B)) ≫ (chosenMulHom P).hom ≫
      actByHom (k := k) (𝟙_ B) :=
  mulHomLeftUnit (chosenMulHom P) ≪≫ (Bicategory.rightUnitor _).symm ≪≫
    whiskerLeftIso _ (mulLeftOne (A := Bᴹᵒᵖ) k).symm ≪≫ (Bicategory.leftUnitor _).symm ≪≫
      whiskerRightIso (P.tensorId (regularObj k B) (regularObj k B)).symm _

/-- The right unit cell, from `1 ⊠ 1, χ, (- ⊗ 1)` to the right unitor. -/
def deltaCell : P.tensorHom (𝟙 (regularObj k B)) (𝟙 (regularObj k B)) ≫ (chosenMulHom P).hom ≫
      actByHom (k := k) (𝟙_ B) ≅ P.rightHom (regularObj k B) :=
  whiskerRightIso (P.tensorId (regularObj k B) (regularObj k B)) _ ≪≫ Bicategory.leftUnitor _ ≪≫
    whiskerLeftIso _ (mulLeftOne (A := Bᴹᵒᵖ) k) ≪≫ Bicategory.rightUnitor _ ≪≫
      (mulHomRightUnit (chosenMulHom P)).symm

/-- The associativity cell has the associator after the right unitor as value. -/
theorem hasValue_omegaCell (a b c : B) :
    HasValue (y := mop (((a ⊗ b) ⊗ c) ⊗ 𝟙_ B)) (y' := mop (a ⊗ (b ⊗ c)))
      (P.pure (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
        (mop c : (regularObj k B).carrier)) (omegaCell P).hom
      ((ρ_ ((a ⊗ b) ⊗ c)).hom ≫ (α_ a b c).hom).mop :=
  ((HasValue.whiskerLeft ((HasValue.whiskerLeft (hasValue_actByOne ((a ⊗ b) ⊗ c))).comp
    (HasValue.of_carried (carried_rightUnitor _ _)))).comp
      (hasValue_mulHomAssoc (chosenMulHom P) a b c)).congr (by simp)

/-- The left unit cell has the inverse unitors as value. -/
theorem hasValue_gammaCell (a : B) :
    HasValue (y := mop a) (y' := mop ((𝟙_ B ⊗ a) ⊗ 𝟙_ B))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop (𝟙_ B)) (mop a))
      (gammaCell P).hom ((λ_ a).inv ≫ (ρ_ (𝟙_ B ⊗ a)).inv).mop :=
  ((hasValue_mulHomLeftUnit (chosenMulHom P) a).comp
    ((HasValue.of_carried (carried_rightUnitor_inv _ _)).comp
      ((HasValue.whiskerLeft ((hasValue_actByOne (𝟙_ B ⊗ a)).inv
          (t' := (ρ_ (𝟙_ B ⊗ a)).inv.mop) (by simp))).comp
        ((HasValue.of_carried (carried_leftUnitor_inv _ _)).comp
          (HasValue.of_carried ((P.carried_tensorId _ _).inv.whiskerRight _)))))).congr (by simp)

/-- The right unit cell has the unitors as value. -/
theorem hasValue_deltaCell (a : B) :
    HasValue (y := mop ((a ⊗ 𝟙_ B) ⊗ 𝟙_ B)) (y' := mop a)
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop (𝟙_ B)))
      (deltaCell P).hom ((ρ_ (a ⊗ 𝟙_ B)).hom ≫ (ρ_ a).hom).mop :=
  ((HasValue.of_carried ((P.carried_tensorId _ _).whiskerRight _)).comp
    ((HasValue.of_carried (carried_leftUnitor _ _)).comp
      ((HasValue.whiskerLeft (hasValue_actByOne (a ⊗ 𝟙_ B))).comp
        ((HasValue.of_carried (carried_rightUnitor _ _)).comp
          ((hasValue_mulHomRightUnit (chosenMulHom P) a).inv
            (t' := (ρ_ a).hom.mop) (by simp)))))).congr (by simp)

end HigherFusion.Suspension

end

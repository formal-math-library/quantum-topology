/-
Values of the inclusion of the delooping and of the naturality cells of the multiplication.
-/
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Opposite
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Values
import Canon.Lemmas.HigherFusion.Suspension.MulCells

/-!
# The comparison cells at pure objects

For a braided category `B` the module functor attached to `X` sends `a` to `a ⊗ X` and the
multiplication sends `a ⊠ b` to `a ⊗ b`. Read at these objects, the constraints of the inclusion
are associators and unitors and the naturality cell of the multiplication is the interchange.

## Main definitions

* `HigherFusion.Suspension.actByHom`: the module functor `a ↦ a ⊗ X`.
* `HigherFusion.Suspension.chosenMulHom`: the chosen multiplication with its values.
* `HigherFusion.Suspension.hasValue_mulNatIso_mop`: the interchange.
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

variable [IsMultifusion k Bᴹᵒᵖ]

/-- The module functor `a ↦ a ⊗ X` of the regular left module category. -/
abbrev actByHom (X : B) : regularObj k B ⟶ regularObj k B := mulLeftHom k (mop X)

/-- This functor sends `a` to `a ⊗ X`. -/
instance mapsActBy (X a : B) :
    Maps (actByHom (k := k) X) (mop a : (regularObj k B).carrier) (mop (a ⊗ X)) :=
  ⟨Iso.refl _⟩

omit [BraidedCategory B] in
/-- It sends `f` to `f ⊗ X`. -/
theorem mapsHom_actBy (X : B) {a a' : B} (f : a ⟶ a') :
    MapsHom (Y := regularObj k B) (y := mop a) (y' := mop a') (actByHom (k := k) X) f.mop
      (z := mop (a ⊗ X)) (z' := mop (a' ⊗ X)) (f ▷ X).mop :=
  (Category.comp_id _).trans (Category.id_comp _).symm

omit [BraidedCategory B] in
/-- The transformation of a morphism `f` has value `a ◁ f`. -/
theorem hasValue_actByMap {X Y : B} (f : X ⟶ Y) (a : B) :
    HasValue (y := mop (a ⊗ X)) (y' := mop (a ⊗ Y)) (mop a : (regularObj k B).carrier)
      (mulLeftMap k f.mop) (a ◁ f).mop :=
  (Category.comp_id _).trans (Category.id_comp _).symm

omit [BraidedCategory B] in
/-- The comparison with the identity has the right unitor as value. -/
theorem hasValue_actByOne (a : B) :
    HasValue (y := mop (a ⊗ 𝟙_ B)) (y' := mop a) (mop a : (regularObj k B).carrier)
      (mulLeftOne (A := Bᴹᵒᵖ) k).hom (ρ_ a).hom.mop
      (f := mapsActBy (𝟙_ B) a) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

omit [BraidedCategory B] in
/-- The comparison with a composite has the associator as value. -/
theorem hasValue_actByComp (X Y a : B) :
    HasValue (y := mop (a ⊗ (X ⊗ Y))) (y' := mop ((a ⊗ X) ⊗ Y))
      (mop a : (regularObj k B).carrier)
      (mulLeftComp (A := Bᴹᵒᵖ) k (mop X) (mop Y)).hom (α_ a X Y).inv.mop
      (f := mapsActBy (X ⊗ Y) a)
      (g := mapsComp (actByHom (k := k) X) (actByHom (k := k) Y) (mop a) (mop (a ⊗ X))
        (mop ((a ⊗ X) ⊗ Y))) := by
  change (α_ a X Y).inv.mop ≫ (mop Y ◁ 𝟙 (mop (a ⊗ X)) ≫ 𝟙 _) = 𝟙 _ ≫ (α_ a X Y).inv.mop
  simp

variable (P : Products.{w, v, u} k Bᴹᵒᵖ)

/-- The chosen multiplication, with its values on pure objects. -/
def chosenMulHom : MulHom P := ⟨mulHom P, mulIso P⟩

/-- The naturality cell of the multiplication has the interchange as value. -/
theorem hasValue_mulNatIso_mop (X Y a b : B) :
    HasValue (y := mop ((a ⊗ X) ⊗ (b ⊗ Y))) (y' := mop ((a ⊗ b) ⊗ (X ⊗ Y)))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
      (F := P.tensorHom (actByHom X) (actByHom Y) ≫ (chosenMulHom P).hom)
      (G := (chosenMulHom P).hom ≫ actByHom (X ⊗ Y))
      (mulNatIso P (mop X) (mop Y)).hom (tensorμ a X b Y).mop := by
  rw [mop_tensorμ]
  exact hasValue_mulNatIso P (mop X) (mop Y) (mop a) (mop b)

end HigherFusion.Suspension

end

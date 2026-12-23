/-
Values of the multiplication and of its naturality cells.
-/
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Interchange
import Canon.Lemmas.HigherFusion.Suspension.Value

/-!
# Values of the multiplication cells

The functor `x ⊗ -` sends `a` to `x ⊗ a`, and the naturality cell of the multiplication has the
interchange as its value at every pure object.

## Main results

* `HigherFusion.Suspension.hasValue_mulNatIso`: the value is the interchange.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction
open TensorCat TensorCat.Suspension
open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFiniteAbelian k A] [IsSemisimple A]

/-- The module functor `x ⊗ -` sends `a` to `x ⊗ a`. -/
instance mapsMulLeftHom (x a : A) : Maps (mulLeftHom k x) a (x ⊗ a : A) :=
  ⟨Iso.refl _⟩

variable (P : Products.{w, v, u} k A)

/-- The naturality cell of the multiplication has the interchange as value. -/
theorem hasValue_mulNatIso (x y a b : A) :
    HasValue (P.pure (X := regular k A) (Y := regular k A) a b) (mulNatIso P x y).hom
      (tensorμ y b x a) := by
  change (mulNatIso P x y).hom.1.app (P.pure (X := regular k A) (Y := regular k A) a b) ≫
      (y ⊗ x) ◁ (mulBox P a b).hom ≫ 𝟙 _ =
    ((mulHom P).functor.map ((P.boxMap (mulLeftHom k x) (mulLeftHom k y) a b).hom ≫
      P.pureHom (X := regular k A) (Y := regular k A) (𝟙 (x ⊗ a)) (𝟙 (y ⊗ b))) ≫
        (mulBox P (x ⊗ a) (y ⊗ b)).hom) ≫ tensorμ y b x a
  refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (mulNatIso_app P x y a b)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (· ≫ _) (congrArg (mulHom P).functor.map
    ((congrArg (_ ≫ ·) (P.pureHom_id _ _)).trans (Category.comp_id _))))).symm
  exact (Category.assoc _ _ _).symm

end HigherFusion.Suspension

end

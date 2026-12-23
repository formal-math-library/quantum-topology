/-
The linear Drinfeld centre is the braided monoidal bicategory of half-braided objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreComparison

/-!
# The linear Drinfeld centre and half-braided objects

The half-braided objects of a linear monoidal bicategory `C` form a linear braided monoidal
bicategory `Z(C)`, whose 2-morphisms are those of `C` that respect the half-braidings.

## Main results

* `Supplements.centreLaws_braiding`: the tensor product and the braiding of `Z(C)`.
* `Supplements.isLinearDrinfeldCentre_iff`: the linear Drinfeld centres of `C` are the linear
  braided monoidal bicategories that are linearly braided equivalent to `Z(C)`.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions FarTopology.Fusion

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}

/-- In the braided monoidal bicategory of half-braided objects a tensor product carries the
composite half-braiding, and the braiding of `X` with `Y` is the half-braiding of `X` at `Y`. -/
theorem centreLaws_braiding (X Y : HalfBraided C) :
    ((centreLaws C).monoidal.tensorObj X Y).braiding.app =
        tensorFamily X.braiding.app Y.braiding.app ∧
      TwoHalfBraiding.Hom.hom ((centreLaws C).braided.braiding.bApp X Y) = X.braiding.app Y.obj :=
  ⟨rfl, rfl⟩

/-- **The linear Drinfeld centre is the braided monoidal bicategory of half-braided objects**: a
linear braided monoidal bicategory is a Drinfeld centre of the linear monoidal bicategory `C`
exactly when it is linearly braided equivalent to the half-braided objects of `C`. -/
theorem isLinearDrinfeldCentre_iff {k : Type*} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] (hC : C.IsLinear k) {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
    (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors) :
    IsLinearDrinfeldCentre Br k C ↔
      @AreBraidedEquivalent k _ Z _ _ _ (HalfBraided C) _ (preadditiveHalfBraided hC)
        (linearHalfBraided hC) MZ _ Br (centreLaws C).braided :=
  ⟨(centreLaws C).areBraidedEquivalent k hC,
    (centreLaws C).isLinearDrinfeldCentre_of_areBraidedEquivalent k hC⟩

end Supplements

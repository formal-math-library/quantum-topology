import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Unique

/-!
# The Drinfeld centre of a connected fusion 2-category

The half-braided objects of a connected fusion 2-category form a linear braided monoidal
2-category, and its Drinfeld centres are the 2-categories equivalent to this one.

## Main results

* `HigherFusion.isLinearDrinfeldCentre_iff_of_connected`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory FurtherProofs.EmergentFermions

namespace HigherFusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
  {Z : Type u₂} [Bicategory.{w₂, v₂} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **The linear Drinfeld centres of a connected fusion 2-category are the braided monoidal
2-categories equivalent to its half-braided objects.** -/
theorem isLinearDrinfeldCentre_iff_of_connected (hD : IsFusionTwoCategory k MD)
    (hconn : ∀ d : D, ¬ Limits.IsZero (𝟙 d) →
      ∃ f : MD.tensorUnit.unit ⟶ d, ¬ Limits.IsZero f) :
    letI := preadditiveHalfBraided hD.isLinear
    letI := linearHalfBraided hD.isLinear
    IsLinearDrinfeldCentre Br k MD ↔
      AreBraidedEquivalent k Br (centreLaws_of_connected hD hconn).braided :=
  ⟨(centreLaws_of_connected hD hconn).areBraidedEquivalent k hD.isLinear,
    (centreLaws_of_connected hD hconn).isLinearDrinfeldCentre_of_areBraidedEquivalent k hD.isLinear⟩

end HigherFusion

/-
The Drinfeld centre of a fusion 2-category is a fusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreOfConnected
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.DirectSums
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Duals
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FiniteSimples
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FusionHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FusionTransfer

/-!
# The Drinfeld centre of a fusion 2-category

The half-braided objects of a connected fusion 2-category form a fusion 2-category. Every fusion
2-category has the Drinfeld centre of a connected one, so its centre is a fusion 2-category, too.

* `FurtherProofs.EmergentFermions.isFusionTwoCategory_halfBraided`
* `FurtherProofs.EmergentFermions.isFusionTwoCategory_of_isLinearDrinfeldCentre`
-/

universe w₀ w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion Limits

namespace FurtherProofs.EmergentFermions

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Bicategory.{w, v} C]
  {MC : MonoidalBicategory C} [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  (hC : IsFusionTwoCategory k MC)
include hC

/-- **The half-braided objects of a connected fusion 2-category are a fusion 2-category.** -/
theorem isFusionTwoCategory_halfBraided
    (hconn : ∀ c : C, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f) :
    letI := preadditiveHalfBraided hC.isLinear
    letI := linearHalfBraided hC.isLinear
    IsFusionTwoCategory k (centreLaws_of_connected hC hconn).monoidal := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  let L := centreLaws_of_connected hC hconn
  have hdual (X : HalfBraided MC) : ∃ P : L.monoidal.DualPair, P.left = X :=
    exists_dualPair_halfBraided hC hconn X
  exact
    { isLinear := (L.isLinearDrinfeldCentre hC.isLinear).1
      isFiniteSemisimpleTwoCategory :=
        { isFiniteSemisimple := fun _ _ => isFiniteSemisimple_halfBraided hC hconn
          hasAdjoints := hasAdjoints_halfBraided hC hconn
          hasFiniteDirectSums := hasFiniteDirectSums_halfBraided hC hconn
          separableMonadsSplit := separableMonadsSplit_halfBraided hC hconn
          finite_equivalenceClasses := finite_simple_centre hC hconn }
      exists_rightDual := hdual
      exists_leftDual := fun X => by
        obtain ⟨P, rfl⟩ := hdual X
        obtain ⟨Q, -, h⟩ := P.exists_reverse_of_hasAdjoints (hasAdjoints_halfBraided hC hconn)
        exact ⟨Q, h⟩
      simple_unit := simple_id_centre hC (X := L.monoidal.tensorUnit.unit) hC.simple_unit }

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **The Drinfeld centre of a fusion 2-category is a fusion 2-category.** -/
theorem isFusionTwoCategory_of_isLinearDrinfeldCentre (h : IsLinearDrinfeldCentre Br k MC) :
    IsFusionTwoCategory k MZ := by
  obtain ⟨M, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    exists_connected_dual_of_freeRetraction hC
  obtain ⟨m, hm⟩ := hA.1
  obtain ⟨H, hH⟩ := (isLinearDrinfeldCentre_iff_of_connected hE hconn).1
    ((isLinearDrinfeldCentre_dual_iff hC hE hM F hm).1 h)
  let _ := preadditiveHalfBraided hE.isLinear
  let _ := linearHalfBraided hE.isLinear
  exact isFusionTwoCategory_of_areMonoidallyEquivalent ⟨H.toMonoidalHomomorphism, hH⟩ h.1
    (isFusionTwoCategory_halfBraided hE hconn)

end FurtherProofs.EmergentFermions

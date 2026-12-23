/-
The Drinfeld centre is unique up to braided equivalence.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Below
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Lift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Linear

/-!
# Uniqueness of the Drinfeld centre

* `FurtherProofs.EmergentFermions.isBiequivalence_toHalfBraided`: a Drinfeld centre of `C` is
  equivalent to the half-braided objects of `C` as a 2-category.
* `FurtherProofs.EmergentFermions.CentreLaws.areBraidedEquivalent`: a linear Drinfeld centre of
  `C` is equivalent to the half-braided objects of `C`.
* `FurtherProofs.EmergentFermions.CentreLaws.isLinearDrinfeldCentre_of_areBraidedEquivalent`: and
  what is equivalent to them is a linear Drinfeld centre.
-/

universe w v u w₁ v₁ u₁ w₀

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- A Drinfeld centre is equivalent to the half-braided objects as a 2-category. -/
theorem isBiequivalence_toHalfBraided {K : CentralHomomorphism Br MC} (hK : K.IsDrinfeldCentre) :
    (toHalfBraided K).IsBiequivalence := by
  refine ⟨fun X => ?_, hK.isEquivalence_lift⟩
  obtain ⟨b, f, e, he⟩ := hK.exists_equivalence X.obj X.braiding
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_of_below (X := (toHalfBraided K).obj b) (Y := X) f
    (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
  exact ⟨b, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩

namespace CentreLaws

variable (k : Type w₀) [Field k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] (L : CentreLaws MC)
  (hC : MC.IsLinear k)

/-- **A Drinfeld centre is equivalent to the half-braided objects.** -/
theorem areBraidedEquivalent (h : IsLinearDrinfeldCentre Br k MC) :
    letI := preadditiveHalfBraided hC
    letI := linearHalfBraided hC
    AreBraidedEquivalent k Br L.braided := by
  let _ := preadditiveHalfBraided hC
  let _ := linearHalfBraided hC
  obtain ⟨-, -, K, hK, hl⟩ := h
  let E := L.liftUnit K hK
  refine ⟨L.lift K E, ⟨⟨fun a b => ⟨fun {_ _ _ _} => Subtype.ext (hl.additive a b).map_add⟩,
    fun a b => ⟨fun η r => Subtype.ext ((hl.linear a b).map_smul η r)⟩⟩,
    Pseudofunctor.IsBiequivalence.isEquivalence (F := (L.lift K E).toPseudofunctor)
      (isBiequivalence_toHalfBraided hK)⟩⟩

/-- **What is equivalent to the half-braided objects is a Drinfeld centre.** -/
theorem isLinearDrinfeldCentre_of_areBraidedEquivalent
    (h : letI := preadditiveHalfBraided hC
      letI := linearHalfBraided hC
      AreBraidedEquivalent k Br L.braided) : IsLinearDrinfeldCentre Br k MC := by
  let _ := preadditiveHalfBraided hC
  let _ := linearHalfBraided hC
  obtain ⟨G, hG⟩ := h
  obtain ⟨ho, hm⟩ := Pseudofunctor.IsEquivalence.isBiequivalence hG.isEquivalence
  refine isLinearDrinfeldCentre_of_isDrinfeldCentre (K := L.centralOf G) hC
    ⟨fun a h => ?_, fun b b' => hm b b'⟩
    ⟨fun a b => ⟨fun {_ _ _ _} => congrArg Subtype.val (hG.isLinear.additive a b).map_add⟩,
      fun a b => ⟨fun η r => congrArg Subtype.val ((hG.isLinear.linear a b).map_smul η r)⟩⟩
  obtain ⟨b, ⟨e⟩⟩ := ho ⟨a, h⟩
  exact ⟨b, e.hom, equivalenceVal e, rfl⟩

end CentreLaws

end FurtherProofs.EmergentFermions

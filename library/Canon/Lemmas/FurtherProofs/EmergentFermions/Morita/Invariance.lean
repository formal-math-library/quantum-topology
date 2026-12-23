/-
A fusion 2-category and its dual have the same Drinfeld centre.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.IsDrinfeldCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LiftHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestBackTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpCentral
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.UniqueCentre

/-!
# Morita invariance of the Drinfeld centre

The endofunctors of a module 2-category over a fusion 2-category are its dual. Half-braided
endofunctors are endofunctors over the endofunctors, and by the double commutant theorem these are
the fusion 2-category itself. So both have the same Drinfeld centre.

* `FurtherProofs.EmergentFermions.isDrinfeldCentre_sharpCentral`,
  `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_sharpCentral`: half-braided endofunctors
  are the Drinfeld centre of the endofunctors over the endofunctors.
* `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_dual_iff`: Morita invariance.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits HigherFusion HigherFusion.Reduction FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M} [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [A.IsLinear k]

/-- **Half-braided endofunctors are the Drinfeld centre of the endofunctors over the
endofunctors**, if the action is a biequivalence onto these. -/
theorem isDrinfeldCentre_sharpCentral (L : CentreLaws (LinearModuleEnd.monoidal k A))
    (hc : (comm k A).IsBiequivalence) : (sharpCentral L).IsDrinfeldCentre where
  exists_equivalence a h := by
    let X : HalfBraided (OppEnd.monoidal k (evalModule k A)) := ⟨a, h⟩
    obtain ⟨γ, hn, hm, -⟩ := exists_cells_of_image (comm k A)
      (X := ⟨_, sharpBraiding (restHalfBraided X)⟩) (X' := X) hc (pairPass k A)
      (fun a b ↦ FurtherTheory.isEquivalence_app (isEquivalence_pairPassTrans k A) (a, b))
      (restBackCell X) (restBackCell_natural X) (restBackCell_tensor X)
    exact ⟨restHalfBraided X, ⟨restBack X, γ, hn, hm⟩,
      Bicategory.Equivalence.mkOfAdjointifyCounit (isEquivalence_restBack X).choose_spec.1.some
        (isEquivalence_restBack X).choose_spec.2.some, rfl⟩
  isEquivalence_lift := isEquivalence_sharpLifting hc

variable [LocallyLinear k M]

/-- The Drinfeld centre of the endofunctors over the endofunctors is linear on 2-morphisms. -/
theorem isLinearDrinfeldCentre_sharpCentral (L : CentreLaws (LinearModuleEnd.monoidal k A))
    (hE : (LinearModuleEnd.monoidal k A).IsLinear k) (hc : (comm k A).IsBiequivalence)
    (hO : have := isLinear_evalModule k A
      (OppEnd.monoidal k (evalModule k A)).IsLinear k) :
    letI := preadditiveHalfBraided hE
    letI := linearHalfBraided hE
    have := isLinear_evalModule k A
    IsLinearDrinfeldCentre L.braided k (OppEnd.monoidal k (evalModule k A)) :=
  letI := preadditiveHalfBraided hE
  letI := linearHalfBraided hE
  have := isLinear_evalModule k A
  isLinearDrinfeldCentre_of_isDrinfeldCentre hO (isDrinfeldCentre_sharpCentral L hc)
    ⟨fun _ _ ↦ ⟨rfl⟩, fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩⟩

/-- **A fusion 2-category and its dual have the same Drinfeld centre.** -/
theorem isLinearDrinfeldCentre_dual_iff {Z : Type u₃} [Bicategory.{w₃, v₃} Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, CategoryTheory.Linear k (a ⟶ b)]
    {MZ : MonoidalBicategory Z} {Br : BraidedMonoidalBicategory MZ.toTensorAssociator
      MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors}
    (hC : IsFusionTwoCategory k MC) (hE : IsFusionTwoCategory k (LinearModuleEnd.monoidal k A))
    (hM : IsFiniteSemisimpleTwoCategory M k) (R : FreeRetraction k A) {m : M}
    (hm : ¬ IsZero (𝟙 m)) :
    IsLinearDrinfeldCentre Br k MC ↔
      IsLinearDrinfeldCentre Br k (LinearModuleEnd.monoidal k A) := by
  have hM' (x y : M) : IsIdempotentComplete (x ⟶ y) :=
    have := (hM.isFiniteSemisimple x y).1
    inferInstance
  have L := centreLaws_of_isFusionTwoCategory hE
  let _ := preadditiveHalfBraided hE.isLinear
  let _ := linearHalfBraided hE.isLinear
  have := isLinear_evalModule k A
  have := hC.isLinear.toLocallyLinear
  have hc := isBiequivalence_comm hC hM' R hm
  have := locallyLinear_linearEnd_of_isBiequivalence hc (isLinear_comm k A)
  have he := areMonoidallyEquivalent_commutant hC hM' R hm
  have h := isLinearDrinfeldCentre_of_areMonoidallyEquivalent k he
    (isLinearDrinfeldCentre_sharpCentral L hE.isLinear hc
      (isLinear_of_areMonoidallyEquivalent k (areMonoidallyEquivalent_symm k he) hC.isLinear))
  have h' := L.isLinearDrinfeldCentre hE.isLinear
  exact ⟨fun hZ ↦ isLinearDrinfeldCentre_of_areBraidedEquivalent hE h'
      (areBraidedEquivalent_of_isLinearDrinfeldCentre hC hZ h),
    fun hZ ↦ isLinearDrinfeldCentre_of_areBraidedEquivalent hC h
      (areBraidedEquivalent_of_isLinearDrinfeldCentre hE hZ h')⟩

end FurtherProofs.EmergentFermions

/-
The suspension of a braided fusion category as a connected fusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedTransfer
import Canon.Lemmas.HigherFusion.Suspension.Characterisation
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.ConnectedModel
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.LinearHomomorphism
import Canon.Lemmas.TensorCat.Functor

/-!
# Suspensions are connected fusion 2-categories

The suspension of a braided fusion category `B` is the fusion 2-category that is connected, every
nonzero object receiving a nonzero 1-morphism from the unit, and in which the endomorphisms of the
unit are `B` as a braided category.

## Main results

* `HigherFusion.isSuspension_iff_connected`
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory MonoidalCategory Bicategory TensorCat Limits
open Functor.LaxMonoidal (μ)

noncomputable section

namespace HigherFusion

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion Supplements.endUnitBraided

variable {k : Type w} [Field k] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- Monoidally equivalent linear 2-categories have the same braided category of endomorphisms of the
unit. -/
theorem isBraidedEquivalent_endUnit {C : Type u₂} [Bicategory.{w₂, v₂} C]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
    {MC : MonoidalBicategory C} (h : AreMonoidallyEquivalent k MD MC) :
    IsBraidedEquivalent k (EndMonoidal MD.tensorUnit.unit) (EndMonoidal MC.tensorUnit.unit) := by
  obtain ⟨H, hl, hH⟩ := h
  let I := MD.tensorUnit.unit
  let Φ := H.endFunctor I ⋙ H.ι.endFunctor
  let _ : Φ.Monoidal := inferInstanceAs (H.endFunctor I ⋙ H.ι.endFunctor).Monoidal
  have hb (f g : EndMonoidal I) :
      μ Φ f g ≫ Φ.map (β_ f g).hom = (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f := by
    have h := UnitBraiding.map_endSwap H
      (θ := (Checks.MonoidalBicategory.monoidalUnit MD).twoUnitors.unitorsIso)
      (Checks.MonoidalBicategory.monoidalUnit MC).twoUnitors.unitorsIso g f
    refine (Iso.eq_inv_comp _).2 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Φ.mapIso (β_ f g)).inv_hom_id).trans
      (Category.comp_id _))
  let _ : Φ.Braided := { toMonoidal := ‹_›, braided := hb }
  have : (H.endFunctor I).IsEquivalence := (Pseudofunctor.IsEquivalence.isBiequivalence hH).2 I I
  have : H.ι.endFunctor.IsEquivalence := endFunctor_isEquivalence H.ι
  have : Φ.IsEquivalence := inferInstanceAs (H.endFunctor I ⋙ H.ι.endFunctor).IsEquivalence
  have := (FurtherProofs.EmergentFermions.additive_and_linear_endFunctor H hl).1
  have := (FurtherProofs.EmergentFermions.additive_and_linear_endFunctor H hl).2
  exact ⟨Φ, inferInstance, IsTensorFunctor.of_isEquivalence Φ, inferInstance⟩

variable [IsAlgClosed k] [CharZero k] {B : Type w} [Category.{w} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [IsFusion k B]

/-- A connected fusion 2-category with `B` as the endomorphisms of its unit is the suspension of
`B`. -/
theorem isSuspension_of_connected (hD : IsFusionTwoCategory k MD)
    (hconn : ∀ X : D, ¬ IsZero (𝟙 X) → ∃ f : MD.tensorUnit.unit ⟶ X, ¬ IsZero f)
    (h : IsBraidedEquivalent k B (EndMonoidal MD.tensorUnit.unit)) : IsSuspension k B MD := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨Φ, iΦ, hΦ, hΦe⟩ := h
  have hβ (X Y : B) : μ Φ X Y ≫ Φ.map (β_ Y X).inv = (MD.tensorUnit.endSwap
      (Checks.MonoidalBicategory.monoidalUnit MD).twoUnitors.unitorsIso (Φ.obj X) (Φ.obj Y)).hom ≫
        μ Φ Y X := by
    have h := iΦ.braided Y X
    refine (Iso.comp_inv_eq (Φ.mapIso (β_ Y X))).2 ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      (Iso.hom_inv_id_assoc _ _))).symm
  have key {M : MonoidalBicategory (SemisimpleModuleCat.{w, w} k Bᴹᵒᵖ)} (d : DeloopingExtension M)
      (h : AreMonoidallyEquivalent k M MD) : IsSuspension k B MD :=
    (isSuspension_iff.{w, w, w} k B d).2 (areMonoidallyEquivalent_symm k h)
  let _ := reverseBraiding B
  obtain ⟨Pr⟩ := TensorCat.Suspension.nonempty_products.{w, w, w} k B
  exact key (Suspension.deloopingExtension.{w, w, w} k B Pr)
    (Reduction.areMonoidallyEquivalent_products hD hconn Pr _ Φ hΦ hβ)

/-- **The suspension `ΣB` is the connected fusion 2-category with `B` as the endomorphisms of its
unit.** -/
theorem isSuspension_iff_connected (hD : IsFusionTwoCategory k MD) :
    IsSuspension k B MD ↔
      (∀ X : D, ¬ IsZero (𝟙 X) → ∃ f : MD.tensorUnit.unit ⟶ X, ¬ IsZero f) ∧
        IsBraidedEquivalent k B (EndMonoidal MD.tensorUnit.unit) := by
  refine ⟨fun h => ?_, fun h => isSuspension_of_connected hD h.1 h.2⟩
  have := hD.isLinear.toLocallyLinear
  obtain ⟨C, _, _, _, MC, hC, hconn, hB⟩ : ∃ (C : Type (w + 1)) (_ : Bicategory.{w, w} C)
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) (_ : ∀ a b : C, Linear k (a ⟶ b))
      (MC : MonoidalBicategory C), IsFusionTwoCategory k MC ∧
      (∀ X : C, ¬ IsZero (𝟙 X) → ∃ f : MC.tensorUnit.unit ⟶ X, ¬ IsZero f) ∧
        IsBraidedEquivalent k B (EndMonoidal MC.tensorUnit.unit) := by
    obtain ⟨C, _, _, _, MC, hC, hconn, Φ, iΦ, hΦe, hΦ, hβ⟩ :=
      @FurtherProofs.EmergentFermions.exists_connected_of_isFusion k _ _ _ B _ _ _ _
        (reverseBraiding B) _
    refine ⟨C, _, _, _, MC, hC, hconn, Φ, { toMonoidal := iΦ, braided := fun X Y => ?_ }, hΦ, hΦe⟩
    have h := hβ (Checks.MonoidalBicategory.monoidalUnit MC).twoUnitors.unitorsIso Y X
    refine (Iso.eq_inv_comp _).2 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Φ.mapIso (β_ X Y)).inv_hom_id).trans
      (Category.comp_id _))
  obtain ⟨M, ⟨d⟩, -, hM⟩ := exists_isSuspension.{w, w, w} k B
  have := hC.isLinear.toLocallyLinear
  have := hM.isLinear.toLocallyLinear
  have h' : AreMonoidallyEquivalent k MC MD := FurtherTheory.areMonoidallyEquivalent_trans
    ((isSuspension_iff.{w, w, w} k B d).1 (isSuspension_of_connected hC hconn hB))
    (areMonoidallyEquivalent_symm k ((isSuspension_iff.{w, w, w} k B d).1 h))
  exact ⟨exists_hom_of_areMonoidallyEquivalent h' hconn,
    hB.trans (isBraidedEquivalent_endUnit h')⟩

end HigherFusion

end

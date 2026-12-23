/-
The unit of the centre and the marked objects of a restriction.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Central

/-!
# The unit of the centre on marked objects

The half-braiding of the unit of the centre passes an object by the unitors. So it restricts to the
marked objects of a restriction whenever the unitors of marked objects belong to the class.

* `FurtherProofs.EmergentFermions.CentreUnit.nonempty_app_rApp_iso`: the half-braiding, followed
  by the right unitor, is the left unitor.
* `FurtherProofs.EmergentFermions.Restriction.admits_centreUnit`: it restricts to marked objects.
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

/-- **The unit of the centre passes every object by the unitors.** -/
theorem CentreUnit.nonempty_app_rApp_iso (U : CentreUnit MD) (y : D) :
    Nonempty (U.braiding.app y ≫ MD.tensorUnit.rApp y ≅ MD.tensorUnit.lApp y) := by
  let V := MD.tensorUnit
  let I := V.unit
  let q := U.braiding.app y
  let p := q ≫ V.rApp y
  let t := MD.tensorHom (V.lApp I) (𝟙 y)
  let c : t ≫ q ≅ (MD.assocApp I I y ≫ MD.tensorHom (𝟙 I) q ≫ MD.assocInvApp I y I ≫
      MD.tensorHom q (𝟙 I) ≫ MD.assocApp y I I) ≫ MD.tensorHom (𝟙 y) (V.lApp I) :=
    U.left U.braiding y
  let e : (MD.assocApp I I y ≫ MD.tensorHom (𝟙 I) p) ≫ p ≅ t ≫ p :=
    Iso.symm <| (α_ _ _ _).symm ≪≫ whiskerRightIso c _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (MD.assocApp I I y ≫ MD.tensorHom (𝟙 I) q ≫
        MD.assocInvApp I y I ≫ MD.tensorHom q (𝟙 I)) (MD.twoUnitors.mu y I).symm) (V.rApp y) ≪⊗≫
      whiskerLeftIso (MD.assocApp I I y ≫ MD.tensorHom (𝟙 I) q ≫ MD.assocInvApp I y I)
        (whiskerRightIso (rightTensorComp q (V.rApp y) I) (V.rApp y) ≪≫ V.rNat p ≪≫
          whiskerRightIso (MD.twoUnitors.rho I y) p) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (MD.assocApp I I y ≫ MD.tensorHom (𝟙 I) q)
        (whiskerRightIso (MD.assocCounitIso I y I) (MD.tensorHom (𝟙 I) (V.rApp y)))) p ≪⊗≫
      whiskerRightIso (whiskerLeftIso (MD.assocApp I I y) (leftTensorComp q (V.rApp y) I)) p
  obtain ⟨E, hE⟩ := U.braiding.isEquivalence y
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ : IsEquivalence p :=
    (show IsEquivalence (U.braiding.braid.app y) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩).comp
      (HigherFusion.isEquivalence_app V.rightUnitor y).1
  have e₁ : MD.assocApp I I y ≫ MD.tensorHom (𝟙 I) p ≅ t := (whiskerRightIsoEquiv η ε _ _).symm e
  have e₂ : t ≫ p ≅ t ≫ V.lApp y :=
    whiskerRightIso (MD.twoUnitors.lambda I y) p ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (V.lNat p).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso e₁ _
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ : IsEquivalence t :=
    (HigherFusion.isEquivalence_app V.leftUnitor I).1.map' (partialObj MD.tensor y)
  exact ⟨(whiskerLeftIsoEquiv η' ε' _ _).symm e₂⟩

/-- The half-braiding of the unit restricts to the marked objects, with any mark `u` of the unit
such that the unitors of every marked object belong to the class for a common mark. -/
theorem Restriction.admits_centreUnit {R : Restriction.{x} MD} (U : CentreUnit MD)
    (hR : ∀ {a b : D} (s : R.Mark a) (t : R.Mark b), (R.Mem s t).IsClosedUnderIsomorphisms)
    {u : R.Mark MD.tensorUnit.unit} (hu : ∀ {a : D} (s : R.Mark a), ∃ t : R.Mark a,
      (R.Mem (R.tensorMark u s) t (MD.tensorUnit.lApp a) ∧
        R.Mem t (R.tensorMark u s) (MD.tensorUnit.leftUnitor.inv.app a)) ∧
      R.Mem (R.tensorMark s u) t (MD.tensorUnit.rApp a) ∧
        R.Mem t (R.tensorMark s u) (MD.tensorUnit.rightUnitor.inv.app a)) :
    R.Admits ⟨MD.tensorUnit.unit, u⟩ U.braiding where
  mem x := by
    obtain ⟨t, ⟨hl, -⟩, -, hr⟩ := hu x.mark
    obtain ⟨i⟩ := U.nonempty_app_rApp_iso x.obj
    have := hR (R.tensorMark u x.mark) (R.tensorMark x.mark u)
    exact (R.Mem _ _).prop_of_iso (whiskerRightIso i.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (appEquivalence MD.tensorUnit.rightUnitor x.obj).unit.symm ≪≫ ρ_ _)
      (R.comp_mem hl hr)
  inv_mem x e he := by
    obtain ⟨t, ⟨-, hl⟩, hr, -⟩ := hu x.mark
    obtain ⟨i⟩ := U.nonempty_app_rApp_iso x.obj
    have := hR (R.tensorMark x.mark u) (R.tensorMark u x.mark)
    rw [← he] at i
    exact (R.Mem _ _).prop_of_iso (whiskerRightIso ((λ_ _).symm ≪≫
      whiskerRightIso e.counit.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ i) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (appEquivalence MD.tensorUnit.leftUnitor x.obj).unit.symm ≪≫ ρ_ _)
      (R.comp_mem hr hl)

end FurtherProofs.EmergentFermions

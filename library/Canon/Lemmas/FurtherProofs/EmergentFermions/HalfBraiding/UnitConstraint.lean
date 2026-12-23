import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.UnitTwist
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion

/-!
# Half-braidings at the unit

Every half-braided object passes the unit object by the unit constraints, and so do tensor products.

* `FurtherProofs.EmergentFermions.nonempty_app_lApp_iso`
* `FurtherProofs.EmergentFermions.nonempty_tensorFamily_lApp_iso`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- **Half-braidings pass the unit by the unit constraints.** -/
theorem nonempty_app_lApp_iso {c : M} (h : TwoHalfBraiding MC c) :
    Nonempty (h.app MC.tensorUnit.unit ≫ MC.tensorUnit.lApp c ≅ MC.tensorUnit.rApp c) := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let U := MC.tensorUnit
  let I := U.unit
  let q := h.app I
  let p := q ≫ U.lApp c
  -- monoidality at `(I, I)`, followed by `(1 ⊗ l) ≫ l`
  let L : (MC.assocApp c I I ≫ h.app (MC.tensorObj I I) ≫ MC.assocApp I I c) ≫
      MC.tensorHom (𝟙 I) (U.lApp c) ≫ U.lApp c ≅ MC.tensorHom (U.rApp c) (𝟙 I) ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.assocApp c I I ≫ h.app (MC.tensorObj I I))
        (whiskerRightIso (((MC.twoUnitors.mu I c).symm ≪≫ MC.tensorHomIso θ.symm (Iso.refl (𝟙 c))))
          (U.lApp c)) ≪⊗≫
      whiskerLeftIso (MC.assocApp c I I)
        (whiskerRightIso (h.squares (U.lApp I)).symm (U.lApp c)) ≪⊗≫
      whiskerRightIso (MC.twoUnitors.mu c I).symm p ≪⊗≫ Iso.refl _
  let R : (MC.tensorHom q (𝟙 I) ≫ MC.assocApp I c I ≫ MC.tensorHom (𝟙 I) q) ≫
      MC.tensorHom (𝟙 I) (U.lApp c) ≫ U.lApp c ≅ MC.tensorHom p (𝟙 I) ≫ p :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (MC.tensorHom q (𝟙 I) ≫ MC.assocApp I c I)
        (whiskerRightIso (leftTensorComp q (U.lApp c) I) (U.lApp c) ≪≫ U.lNat p) ≪⊗≫
      whiskerLeftIso (MC.tensorHom q (𝟙 I))
        (whiskerRightIso (MC.twoUnitors.lambda c I).symm p) ≪⊗≫
      whiskerRightIso (rightTensorComp q (U.lApp c) I) p ≪⊗≫ Iso.refl _
  let e : MC.tensorHom p (𝟙 I) ≫ p ≅ MC.tensorHom (U.rApp c) (𝟙 I) ≫ p :=
    R.symm ≪≫ whiskerRightIso (h.monoidality I I).symm _ ≪≫ L
  obtain ⟨E, hE⟩ := h.isEquivalence I
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ : IsEquivalence p :=
    (show IsEquivalence (h.braid.app I) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩).comp
      (HigherFusion.isEquivalence_app U.leftUnitor c).1
  have := isEquivalence_partialObj_mapFunctor MC (MC.tensorObj c I) c
  exact ⟨(((partialObj MC.tensor I).mapFunctor (MC.tensorObj c I) c).asEquivalence
    ).fullyFaithfulFunctor.preimageIso ((whiskerRightIsoEquiv η ε _ _).symm e)⟩

/-- A tensor product passes the unit by the unit constraints if its factors do. -/
theorem nonempty_tensorFamily_lApp_iso {a b : M} {h : BraidFamily MC.toTensorAssociator a}
    {l : BraidFamily MC.toTensorAssociator b}
    (hh : Nonempty (h MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a ≅ MC.tensorUnit.rApp a))
    (hl : Nonempty (l MC.tensorUnit.unit ≫ MC.tensorUnit.lApp b ≅ MC.tensorUnit.rApp b)) :
    Nonempty (tensorFamily h l MC.tensorUnit.unit ≫ MC.tensorUnit.lApp (MC.tensorObj a b) ≅
      MC.tensorUnit.rApp (MC.tensorObj a b)) := by
  obtain ⟨e⟩ := hh
  obtain ⟨e'⟩ := hl
  let U := MC.tensorUnit
  let I := U.unit
  let i₁ : MC.tensorHom (h I) (𝟙 b) ≫ MC.assocApp I a b ≫ U.lApp (MC.tensorObj a b) ≅
      MC.tensorHom (U.rApp a) (𝟙 b) :=
    whiskerLeftIso _ (MC.twoUnitors.lambda a b).symm ≪≫ rightTensorComp (h I) (U.lApp a) b ≪≫
      MC.tensorHomIso e (Iso.refl _)
  let i₂ : MC.tensorHom (𝟙 a) (l I) ≫ MC.tensorHom (𝟙 a) (U.lApp b) ≅
      MC.tensorHom (𝟙 a) (U.rApp b) :=
    leftTensorComp (l I) (U.lApp b) a ≪≫ MC.tensorHomIso (Iso.refl _) e'
  exact ⟨Iso.refl ((MC.assocApp a b I ≫ MC.tensorHom (𝟙 a) (l I) ≫ MC.assocInvApp a I b ≫
      MC.tensorHom (h I) (𝟙 b) ≫ MC.assocApp I a b) ≫ U.lApp (MC.tensorObj a b)) ≪⊗≫
    whiskerLeftIso (MC.assocApp a b I ≫ MC.tensorHom (𝟙 a) (l I) ≫
      MC.assocInvApp a I b) (i₁ ≪≫ MC.twoUnitors.mu a b) ≪⊗≫
    whiskerLeftIso (MC.assocApp a b I ≫ MC.tensorHom (𝟙 a) (l I))
      (whiskerRightIso (MC.assocCounitIso a I b) (MC.tensorHom (𝟙 a) (U.lApp b))) ≪⊗≫
    whiskerLeftIso (MC.assocApp a b I) i₂ ≪⊗≫ (MC.twoUnitors.rho a b).symm⟩

end FurtherProofs.EmergentFermions
end

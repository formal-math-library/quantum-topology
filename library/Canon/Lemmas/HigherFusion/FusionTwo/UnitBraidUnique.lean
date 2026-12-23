/-
The half-braiding of the unit of a monoidal bicategory is determined by its unitors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PullBraiding
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorCells

/-!
# Uniqueness of the braidings of the unit

Let braidings of the unit be such that the left unitor of one half-braided object, equivalent to the
unit, carries cells from the composite braidings to those of the object.  Then the unit passes every
object through the two unitors (`nonempty_iso_unitBraid`).
-/

universe w v u

open CategoryTheory Bicategory
open FurtherNotions.UnitUnique FurtherProofs.EmergentFermions

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- Tensoring with an object equivalent to the unit reflects isomorphisms of 1-cells. -/
theorem nonempty_iso_of_tensorHom_id {X : M} {i : X ⟶ MC.tensorUnit.unit}
    (hi : Bicategory.IsEquivalence i) {a b : M} {f g : a ⟶ b}
    (t : MC.tensorHom f (𝟙 X) ≅ MC.tensorHom g (𝟙 X)) : Nonempty (f ≅ g) := by
  let s (k : a ⟶ b) : MC.tensorHom k (𝟙 X) ≫ MC.tensorHom (𝟙 b) i ≫ MC.tensorUnit.rApp b ≅
      (MC.tensorHom (𝟙 a) i ≫ MC.tensorUnit.rApp a) ≫ k :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (MC.tensorInterchange k i) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (MC.tensorUnit.rNat k) ≪≫ (α_ _ _ _).symm
  exact nonempty_iso_of_comp ((SymBicatGeneral.isEquivalence_tensorHom _ (.id a) hi).comp
    (isEquivalence_rApp _ a)) ((s f).symm ≪≫ whiskerRightIso t _ ≪≫ s g)

/-- Braidings of the unit over which the left unitor of a half-braided object, equivalent to the
unit, carries cells are composites of the unitors. -/
theorem nonempty_iso_unitBraid {X : M} {i : X ⟶ MC.tensorUnit.unit}
    (hi : Bicategory.IsEquivalence i) (h : TwoHalfBraiding MC X)
    {e : BraidFamily MC.toTensorAssociator MC.tensorUnit.unit}
    (γ : CellOver MC.toTensorAssociator (tensorFamily e h.app) h.app (MC.tensorUnit.lApp X))
    (x : M) : Nonempty (e x ≅ MC.tensorUnit.lApp x ≫ MC.tensorUnit.rInvApp x) := by
  have ha : Bicategory.IsEquivalence (MC.assocInvApp MC.tensorUnit.unit x X) :=
    ⟨_, ⟨(MC.assocCounitIso _ _ _).symm⟩, ⟨(MC.assocUnitIso _ _ _).symm⟩⟩
  obtain ⟨t⟩ := nonempty_iso_of_comp_right (SymBicatGeneral.isEquivalence_tensorHom _ (.id x)
    (isEquivalence_lApp _ X)) ((γ x).symm ≪≫ leftUnitorCell MC h.app x)
  obtain ⟨t⟩ := nonempty_iso_of_comp (isEquivalence_assocApp _ _ _) t
  obtain ⟨t⟩ := nonempty_iso_of_comp
    (SymBicatGeneral.isEquivalence_tensorHom _ (.id _) (isEquivalence_braid h x)) t
  obtain ⟨t⟩ := nonempty_iso_of_comp ha t
  obtain ⟨t⟩ := nonempty_iso_of_comp_right (isEquivalence_assocApp _ _ _) t
  exact nonempty_iso_of_tensorHom_id hi t

end HigherFusion

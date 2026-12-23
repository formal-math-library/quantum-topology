/-
Equivalent centered bimodule categories on compact objects.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactRestriction
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactCentered

/-!
# Equivalences on compact objects

* `HigherFusion.areEquivalent_compactCentered`: equivalent centered bimodule categories have
  equivalent compact objects.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

variable {k : Type u} [Field k] {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D}

/-- The equivalence of categories of an equivalence of centered bimodule categories. -/
def equivalenceOfCentered (e : Bicategory.Equivalence M N) : M.carrier ≌ N.carrier :=
  .mk e.hom.toHom.toBimoduleFunctor.toFunctor e.inv.toHom.toBimoduleFunctor.toFunctor
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
      congrArg Subtype.val e.unit.inv_hom_id⟩
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
      congrArg Subtype.val e.counit.inv_hom_id⟩

/-- Equivalent centered bimodule categories have equivalent compact objects. -/
theorem areEquivalent_compactCentered (hX : IsObj X) (hY : IsObj Y) (hC : IsOne C) (hD : IsOne D)
    (hM : IsTwo M) (hN : IsTwo N) (e : Bicategory.Equivalence M N) :
    (compactCentered hX hY hC hD M hM).AreEquivalent (compactCentered hX hY hC hD N hN) := by
  have hF : PreservesCompactObjects e.hom.toHom.toBimoduleFunctor.toFunctor := fun x _ =>
    isCardinalPresentable_of_equivalence x Cardinal.aleph0.{u} (equivalenceOfCentered e)
  have hG : PreservesCompactObjects e.inv.toHom.toBimoduleFunctor.toFunctor := fun x _ =>
    isCardinalPresentable_of_equivalence x Cardinal.aleph0.{u} (equivalenceOfCentered e).symm
  let hM' : IsCompactBimod M.toBimodCatB := ⟨hM.1, hM.2.1, hM.2.2⟩
  let hN' : IsCompactBimod N.toBimodCatB := ⟨hN.1, hN.2.1, hN.2.2⟩
  refine ⟨compactHom hC.1 hD.1 hM' hN' e.hom.toHom hF, compactHom hC.1 hD.1 hN' hM' e.inv.toHom hG,
    ⟨fun p m => ?_, fun p m => ?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · ext
    exact e.hom.centering_comm (p.1.obj, p.2.obj) m.obj
  · ext
    exact e.inv.centering_comm (p.1.obj, p.2.obj) m.obj
  · exact (compactRestriction hC.1 hD.1 hM' hM').mapIso
      (X := ⟨e.hom.toHom ≫ e.inv.toHom, fun x hx => hG _ (hF x hx)⟩) (Y := ⟨𝟙 _, fun _ hx => hx⟩)
      (ObjectProperty.isoMk _ ⟨e.unit.inv, e.unit.hom, e.unit.inv_hom_id, e.unit.hom_inv_id⟩)
  · exact (compactRestriction hC.1 hD.1 hN' hN').mapIso
      (X := ⟨e.inv.toHom ≫ e.hom.toHom, fun x hx => hF _ (hG x hx)⟩) (Y := ⟨𝟙 _, fun _ hx => hx⟩)
      (ObjectProperty.isoMk _
        ⟨e.counit.hom, e.counit.inv, e.counit.hom_inv_id, e.counit.inv_hom_id⟩)

end HigherFusion

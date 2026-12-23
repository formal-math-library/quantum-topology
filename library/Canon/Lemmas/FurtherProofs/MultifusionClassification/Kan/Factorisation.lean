/-
Equivariant factorisation of maps through Kan fibrations.
-/
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.EquivariantReplacement

/-!
# Equivariant fibrations

## Main results

* `FurtherProofs.ActionSimplex.exists_factorisation`: an equivariant map is an equivariant
  anodyne extension followed by an equivariant Kan fibration.
* `FurtherProofs.MultifusionClassification.exists_fibration_factorisation`: the same for
  superspaces.
-/

open CategoryTheory MonoidalCategory HigherCat HigherFusion Limits HomotopicalAlgebra
open MorphismProperty

open scoped SSet.modelCategoryQuillen

universe u w

namespace FurtherProofs

namespace ActionSimplex

variable (G : SSet.{u}) [MonObj G]

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- The forgetful functor carries maps that lift free horns to Kan fibrations. -/
theorem fibration_underlying_map {P Q : (ActionSimplex G)ᵒᵖ ⥤ Type u} {p : P ⟶ Q}
    (hp : (freeHorns G).rlp p) : Fibration ((underlying G).map p) := by
  rw [fibration_iff, SSet.modelCategoryQuillen.fibrations_eq]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact ((freeAdjunction G).hasLiftingProperty_iff _ p).1
    (hp _ (ofHoms.mk (⟨n, i⟩ : (n : ℕ) × Fin (n + 2))))

/-- An equivariant map is an equivariant anodyne extension followed by an equivariant Kan
fibration. -/
theorem exists_factorisation {X Y : Mod SSet.{u} G} (g : X ⟶ Y) :
    ∃ (Z : Mod SSet.{u} G) (i : X ⟶ Z) (q : Z ⟶ Y), i ≫ q = g ∧
      SSet.anodyneExtensions i.hom ∧ Fibration q.hom := by
  have : HasSmallObjectArgument.{u} (freeHorns G) :=
    ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩
  let data := factorizationData (freeHorns G).rlp.llp (freeHorns G).rlp ((toPresheaf G).map g)
  refine ⟨(toMod G).obj data.Z, (toPresheafToModIso G).inv.app X ≫ (toMod G).map data.i,
    (toMod G).map data.p ≫ (toPresheafToModIso G).hom.app Y, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← (toMod G).map_comp_assoc, data.fac]
    exact (congrArg _ ((toPresheafToModIso G).hom.naturality g)).trans (Iso.inv_hom_id_app_assoc ..)
  · exact (SSet.anodyneExtensions.cancel_left_of_respectsIso
      ((Mod.forget G).map ((toPresheafToModIso G).inv.app X)) _).2
      (anodyneExtensions_underlying_map G data.hi)
  · exact (fibration_iff _).2 (((fibrations SSet.{u}).cancel_right_of_respectsIso _
      ((Mod.forget G).map ((toPresheafToModIso G).hom.app Y))).2
        ((fibration_iff _).1 (fibration_underlying_map G data.hp)))

end ActionSimplex

namespace MultifusionClassification

/-- A map of superspaces is a weak equivalence followed by a Kan fibration. -/
theorem exists_fibration_factorisation {B W : Superspace.{w}} (g : B ⟶ W) :
    ∃ (B' : Superspace.{w}) (i : B ⟶ B') (q : B' ⟶ W), i ≫ q = g ∧
      IsEquivariantWeakEquivalence i ∧ Fibration q.hom := by
  obtain ⟨B', i, q, h, hi, hq⟩ := ActionSimplex.exists_factorisation _ g
  exact ⟨B', i, q, h, IsWeakEquivalence.of_anodyneExtensions hi, hq⟩

end MultifusionClassification

end FurtherProofs

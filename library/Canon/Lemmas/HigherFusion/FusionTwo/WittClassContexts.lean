import Canon.HigherFusion.FusionTwo.Classification.WittClass
import Canon.Lemmas.HigherFusion.FusionTwo.ContextClass
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace

/-!
# The map `[-]` in terms of functorial contexts

## Main result

* `HigherFusion.isWittClass_iff`: the map `[-]` is given by any functorial contexts with the
  categories as endomorphisms of their units.
-/

universe u

open CategoryTheory ShortProofs.HigherFusion.WittVertices

namespace HigherFusion

variable {k : Type u} [Field k] {F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0}
  (hF : ∀ A, F.map (SVectNondegenerate.parityAction.app A) =
    (WittContext.parityAction 0).app (F.obj A))
  (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor) {B W : Superspace.{u + 1}}
  [SSet.KanComplex W.X] {v : nondegenerateSpace k ⟶ B} {w : witt k ⟶ W} {Br : B ⟶ W}

include η in
/-- **No choice of contexts.** `[-]` is given by any functorial contexts with the categories as
endomorphisms of their units. -/
theorem isWittClass_iff : IsWittClass v w Br ↔ HigherCat.IsEquivariantWeakEquivalence v ∧
    HigherCat.IsEquivariantWeakEquivalence w ∧
      Superspace.Homotopic (ofStrings k ≫ v ≫ Br) (contextClass F hF ≫ w) := by
  have h₁ := IdInvolution.homotopic_superspaceMap
    (fromPositive (exists_delooping k).choose_spec.choose) positiveDelooping_map_parity
    delooping_map_parity (wittClass k ≫ w)
  have h₂ := IdInvolution.homotopic_superspaceMap (fromPositive η) positiveDelooping_map_parity hF
    (wittClass k ≫ w)
  exact ⟨fun ⟨hv, hw, h⟩ => ⟨hv, hw, h.trans (h₁.symm.trans h₂)⟩,
    fun ⟨hv, hw, h⟩ => ⟨hv, hw, h.trans (h₂.symm.trans h₁)⟩⟩

end HigherFusion

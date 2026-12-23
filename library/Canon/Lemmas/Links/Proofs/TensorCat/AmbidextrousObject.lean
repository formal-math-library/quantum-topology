import Canon.Lemmas.Links.Proofs.TensorCat.LeftPartialTrace
import Canon.Lemmas.Links.Proofs.TensorCat.RibbonFunctor
import Canon.Other.Proofs.Category.AmbidextrousObject
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace

/-!
# Ambidextrous objects of ribbon categories

`ModifiedTrace.IsAmbidextrous` is a condition on an object of a braided category with duals and on
an automorphism `θ` of the identity functor, which is to be a ribbon structure.
`Canon.IsAmbidextrous` is a condition on an object of a category with a structure
`Canon.RibbonCategory`. The two kinds of ribbon structures correspond, by
`Published.Links.RibbonFunctor.ribbonCategoryEquiv`, and across this correspondence the partial
traces and the ambidextrous objects are the same.

## Main results

* `Published.Links.AmbidextrousObject.rightPartialTrace_eq`: the right partial traces of a ribbon
  category agree. For the left ones see `Published.Links.LeftPartialTrace.leftPartialTrace_eq`.
* `Published.Links.AmbidextrousObject.isAmbidextrous_iff`: the two notions of an ambidextrous object
  agree.
* `Published.Links.AmbidextrousObject.isAmbidextrous_iff_exists`: the same, for an automorphism of
  the identity functor that is not known to be a ribbon structure.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.AmbidextrousObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- For a ribbon structure `θ` and its pivotal structure, every morphism has the same right partial
trace `Canon.rightPartialTrace` and `ModifiedTrace.rightPartialTrace`. -/
theorem rightPartialTrace_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (W : C) {X Y : C}
    (f : X ⊗ W ⟶ Y ⊗ W) :
    letI := toOtherRibbonCategory θ hθ
    Canon.rightPartialTrace W f = ModifiedTrace.rightPartialTrace θ W f := by
  let _ := toOtherRibbonCategory θ hθ
  rw [Canon.rightPartialTrace, Canon.pivotalEvaluation_eq]
  rfl

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- **The two notions of an ambidextrous object agree**: an object of a ribbon category satisfies
`Canon.IsAmbidextrous` exactly when it satisfies `ModifiedTrace.IsAmbidextrous` for the
corresponding ribbon structure. -/
theorem isAmbidextrous_iff [r : Canon.RibbonCategory C] (J : C) :
    Canon.IsAmbidextrous k J ↔
      ModifiedTrace.IsAmbidextrous k (RibbonFunctor.ribbonCategoryEquiv C r).1 J := by
  obtain ⟨hθ, h⟩ : ∃ hθ : IsRibbon (otherTwist C), toOtherRibbonCategory (otherTwist C) hθ = r :=
    ⟨isRibbon_otherTwist C, rfl⟩
  have hf (f : J ⊗ J ⟶ J ⊗ J) : Canon.leftPartialTrace J f = Canon.rightPartialTrace J f ↔
      ModifiedTrace.leftPartialTrace (otherTwist C) J f =
        ModifiedTrace.rightPartialTrace (otherTwist C) J f := by
    rw [← LeftPartialTrace.leftPartialTrace_eq hθ, ← rightPartialTrace_eq hθ, h]
  exact ⟨fun hJ => ⟨hθ, hJ.1.1, fun f => (hf f).1 (hJ.2 f)⟩,
    fun hJ => ⟨⟨hJ.2.1⟩, fun f => (hf f).2 (hJ.2.2 f)⟩⟩

/-- An object satisfies `ModifiedTrace.IsAmbidextrous` for an automorphism `θ` of the identity
functor exactly when `θ` is a ribbon structure and the object satisfies `Canon.IsAmbidextrous` for
the corresponding structure `Canon.RibbonCategory`. -/
theorem isAmbidextrous_iff_exists (θ : 𝟭 C ≅ 𝟭 C) (J : C) :
    ModifiedTrace.IsAmbidextrous k θ J ↔
      ∃ hθ : IsRibbon θ, letI := toOtherRibbonCategory θ hθ; Canon.IsAmbidextrous k J :=
  ⟨fun h => ⟨h.1, (@isAmbidextrous_iff _ _ _ _ _ k _ _ _ (toOtherRibbonCategory θ h.1) J).2 h⟩,
    fun ⟨hθ, h⟩ => (@isAmbidextrous_iff _ _ _ _ _ k _ _ _ (toOtherRibbonCategory θ hθ) J).1 h⟩

end Published.Links.AmbidextrousObject

import Canon.Lemmas.FurtherTheory.FusionTwo.EvaluationTensor
import Canon.Lemmas.FurtherTheory.FusionTwo.RetractionLift
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Biequivalence
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion

/-!
# Endofunctors of the regular module of a connected fusion 2-category

## Main results

* `FurtherTheory.areMonoidallyEquivalent_regularEnd`: a connected fusion 2-category is monoidally
  equivalent to the endofunctors of its regular module.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction ModuleTwoCategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {k : Type w} [Field k]
  [IsAlgClosed k] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- **A connected fusion 2-category is monoidally equivalent to the endofunctors of its regular
module**, through evaluation at the unit. -/
theorem areMonoidallyEquivalent_regularEnd (h : IsFusionTwoCategory k MC)
    (hconn : ∀ d : C, ¬ Limits.IsZero (𝟙 d) →
      ∃ f : MC.tensorUnit.unit ⟶ d, ¬ Limits.IsZero f) :
    haveI := h.isLinear.toLocallyLinear
    haveI := isLinear_regular k h.isLinear
    AreMonoidallyEquivalent k MC (LinearModuleEnd.monoidal k (regular MC)) := by
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular k h.isLinear
  let E := LinearModuleEnd.evaluation k (regular MC) MC.tensorUnit.unit
  have hE : E.IsEquivalence := LinearModuleEnd.evaluation_isEquivalence k
  have hm := hE.isBiequivalence.2
  have hf := h.isFiniteSemisimpleTwoCategory
  let r : ∀ X, PointRetraction (LinearModuleEnd.unit k (regular MC)) X := fun X =>
    (nonempty_pointRetraction_of_map E (R := LinearModuleEnd.unit k (regular MC)) (X := X)
      (exists_pointRetraction_of_connected hf MC.tensorUnit.unit hconn (E.obj X)).choose).some
  have hF := isFusion_endUnit h
  have hI (z : 𝟙 MC.tensorUnit.unit ⟶ 𝟙 MC.tensorUnit.unit) :
      ∃ c : k, z = c • 𝟙 (𝟙 MC.tensorUnit.unit) := by
    obtain ⟨c, hc⟩ := (TensorCat.IsFusion.unit_end (k := k)
      (C := EndMonoidal MC.tensorUnit.unit)).2 z
    exact ⟨c, hc.symm⟩
  obtain ⟨H, hH⟩ := exists_monoidalHomomorphism
    (MB := LinearModuleEnd.monoidal k (regular MC)) r hI
    (isEquivalence_id MC.tensorUnit.unit) h.isLinear (evalTensor MC k) fun X =>
      (X.2.1.isEquivalence_χApp _ _).comp (isEquivalence_map X.2.1.toPseudofunctor
        (Bicategory.isEquivalence_app MC.tensorUnit.rightUnitor _))
  have hs : AreMonoidallyEquivalent k (LinearModuleEnd.monoidal k (regular MC)) MC :=
    ⟨H, hH ▸ ⟨⟨fun F G => ⟨rfl⟩, fun F G => ⟨fun _ _ => rfl⟩⟩, hE⟩⟩
  exact areMonoidallyEquivalent_symm k hs

end FurtherTheory

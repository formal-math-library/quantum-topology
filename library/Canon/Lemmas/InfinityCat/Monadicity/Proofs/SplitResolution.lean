/-
Split resolutions of the modules over a monad.
-/
import Canon.InfinityCat.Monad
import Canon.Lemmas.InfinityCat.BarResolution.Proofs.Forget
import Canon.Lemmas.InfinityCat.BarResolution.Proofs.LeftModules
import Canon.Lemmas.InfinityCat.Monadicity.EvaluationTensored

/-!
# Split resolutions of modules over monads

Every module over a monad is a colimit of a simplicial module that is split by the forgetful map:
the bar resolution of left modules, for the evaluation of endofunctors (Lurie, *Higher algebra*,
Proposition 4.7.3.14).

## Main results

* `InfinityCat.Monadicity.exists_splitResolution`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- A functor carries a simplicial object that is split over another functor to a split one. -/
theorem IsGSplit.comp_functor {X Y Z : SSet.{u}} {G : X ⟶ Y} {V : SimplicialObjectIn X}
    (h : IsGSplit G V) (H : Y ⟶ Z) : IsGSplit (G ≫ H) V := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W ≫ H, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ H) hW).trans (Category.assoc _ _ _))⟩

namespace Monadicity

/-- **Bar resolutions over a monad.**  Every module is a colimit of a simplicial module that is
split after forgetting, the end of a bar lift. -/
theorem exists_splitResolution {C : SSet.{u}} [Quasicategory C] (T : (monads C) _⦋0⦌)
    (m : (monadModules C T) _⦋0⦌) :
    ∃ (B : nerve AugBotDelta.{u}ᵒᵖ ⊗ monadModules C T ⟶ monadModules C T)
      (l : Δ[1] ⊗ BarWedge.Shape (monadModules C T) ⟶ evaluationTotal C),
      BarWedge.IsBarLift (evaluationAction C)
        (MonoidalClosed.uncurry (leftModulesOverι (compositionMonoidal C) (evaluationAction C) T))
        l ∧
      B ≫ leftModulesOverι (compositionMonoidal C) (evaluationAction C) T = BarWedge.barFamily l ∧
      IsColimitCocone (lift AugBotDelta.cocone (SSet.const m) ≫ B) m ∧
      IsGSplit (monadModulesForget C T) (ι₀ ≫ lift AugBotDelta.cocone (SSet.const m) ≫ B) := by
  have hT := isLeftTensored_evaluationAction C
  obtain ⟨B, l, hl, hB, -, hcol⟩ := hT.exists_barResolution T
  refine ⟨B, l, hl, hB, hcol m, ?_⟩
  have h₀ : ι₀ ≫ lift AugBotDelta.cocone (SSet.const m) ≫ B =
      nerveMap AugBotDelta.ofDelta.{u}.op ≫ lift (𝟙 _) (SSet.const m) ≫ B := by
    simp only [← Category.assoc]
    refine congrArg (· ≫ B) ?_
    ext d y <;> rfl
  rw [h₀]
  exact (hT.isGSplit_barResolution hl hB m).comp_functor (evaluationUnderlying C)

end Monadicity

end InfinityCat

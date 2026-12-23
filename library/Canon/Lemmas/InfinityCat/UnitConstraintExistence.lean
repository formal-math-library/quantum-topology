import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Unital actions exist

Let `S` be an object of `U` at which evaluation is an equivalence from the colimit-preserving
functors `U ⟶ E` to `E` for every presentable stable `E`.  Then `U` acts on each such category by a
functor that preserves colimits in each variable, with `S` as unit.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.1.

## Main result

* `InfinityCat.exists_isUnitConstraint`: existence.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry)

namespace InfinityCat

variable {U C : SSet.{u}} [Quasicategory U] [Quasicategory C] {S : U _⦋0⦌}

/-- **A category on which evaluation at `S` is an equivalence has a unital action of `U`.** -/
theorem exists_isUnitConstraint (hC : IsPresentable.{w} C)
    (h : IsEquivalence ((cocontinuousFunctors.{w} U C).ι ≫ SSet.evalAt C S)) :
    ∃ (a : U ⊗ C ⟶ C) (η : C ⊗ Δ[1] ⟶ C),
      PreservesColimitsInEachVariable.{w} a ∧ IsUnitConstraint S a η := by
  have hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hC.1 hK
  obtain ⟨a, ha, e⟩ := exists_evaluationExtension h (𝟙 C)
  have hrow : ∀ c, (curry a).app _ c ∈ cocontinuousMaps.{w} U C := fun c => by
    change SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
    exact ha c
  let k : C ⟶ (cocontinuousFunctors.{w} U C : SSet.{u}) :=
    Subcomplex.lift (curry a) (range_le_fullSubcomplex (P := cocontinuousMaps.{w} U C) _ hrow)
  have hk : k ≫ (cocontinuousFunctors.{w} U C).ι = curry a := Subcomplex.lift_ι _ _
  have : Quasicategory (cocontinuousFunctors.{w} U C : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have hke : IsEquivalence k := by
    refine h.of_comp_right ((isEquivalence_of_isIso_map (𝟙 C)).of_areNaturallyEquivalent ?_)
    rw [reassoc_of% hk, comp_evalAt, MonoidalClosed.uncurry_curry]
    exact e.symm
  have hc : SSet.PreservesSmallColimits.{w} (curry a) := by
    rw [← hk]
    exact (preservesSmallColimits_fullSubcomplex_lift_iff
      (fun K hK => hasColimitsOfShape_functors (hcol K hK)) (cocontinuousMaps.{w} U C)
      (cocontinuousMaps_closed hcol) k).1 (IsEquivalence.preservesSmallColimits hke)
  obtain ⟨η, η₀, η₁, hη⟩ := e
  refine ⟨a, η, ⟨ha, fun m => ?_⟩, η₀, η₁, hη⟩
  have := (preservesSmallColimits_into_functors_iff hcol (curry a)).1 hc m
  rwa [comp_evalAt, MonoidalClosed.uncurry_curry] at this

end InfinityCat

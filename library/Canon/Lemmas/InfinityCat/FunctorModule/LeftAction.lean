import Canon.InfinityCat.ModuleExteriorProduct
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.Checks.InfinityCat.SelfModuleActions
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain

/-!
# The module of a symmetric monoidal functor as a left action

A symmetric monoidal functor `f : V ⟶ B` makes `B` a module over `V`.  Restricted along the cut
functor it is the left action of the monoidal infinity-category below `V` through the monoidal
functor below `f`.

## Main results

* `InfinityCat.functorModule.exists_iso_leftModuleOfFunctor`: the two actions are the same.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {V B : SSet.{u}} {p : V ⟶ NFin.{u}} {q : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- Restricted along the cut functor, the map of a module over itself to the algebra is that of the
action from the left. -/
theorem selfTensored.exists_iso_toOperad (hq : IsCoCartesianFibration q) :
    ∃ e : (selfTensored (associativeMonoidal q) : SSet.{u}) ≅
        commutativeModuleRestriction (selfModule.toBase q),
      e.hom ≫ commutativeModuleRestrictionToMonoidal q (selfModule.toBase q)
          (selfModule.toAlgebra q) (selfModule.toAlgebra_comp q) =
        selfTensored.toOperad (associativeMonoidal q) := by
  obtain ⟨e, he, he'⟩ := Checks.SelfModuleActions.exists_iso_selfTensored hq
  refine ⟨e, pullback.hom_ext ?_ ?_⟩
  · rw [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst,
      selfModule.toAlgebra, reassoc_of% he', map_arrowEnd, selfTensored.toOperad, Category.assoc]
  · rw [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_snd, he]
    rfl

namespace functorModule

/-- The two maps of the module lie over the same pointed sets. -/
theorem toAlgebra_comp (hf : f ≫ q = p) :
    toAlgebra q f ≫ p = toBase q f ≫ NMarked.collapse := by
  rw [toAlgebra, toBase, Category.assoc, ← selfModule.toAlgebra_comp, ← hf,
    ← pullback.condition_assoc]

/-- **The module of a functor as a left action.**  Restricted along the cut functor, the module of
`f` is the left action through the base change of `f`, with the same map to the algebra. -/
theorem exists_iso_leftModuleOfFunctor (hq : IsCoCartesianFibration q) (hf : f ≫ q = p)
    {f' : associativeMonoidalTotal p ⟶ associativeMonoidalTotal q}
    (h₁ : f' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f)
    (h₂ : f' ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ e : leftModuleOfFunctor (associativeMonoidal q) f' ≅
        commutativeModuleRestriction (toBase q f),
      e.hom ≫ commutativeModuleRestrictionToMonoidal p (toBase q f) (toAlgebra q f)
          (toAlgebra_comp hf) =
        leftModuleOfFunctor.toAlgebra (associativeMonoidal q) f' := by
  obtain ⟨e, he⟩ := selfTensored.exists_iso_toOperad hq
  let g : commutativeModuleRestriction (toBase q f) ⟶
      commutativeModuleRestriction (selfModule.toBase q) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hg₁ : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have h : IsPullback g
      (commutativeModuleRestrictionToMonoidal p (toBase q f) (toAlgebra q f) (toAlgebra_comp hf))
      (commutativeModuleRestrictionToMonoidal q (selfModule.toBase q) (selfModule.toAlgebra q)
        (selfModule.toAlgebra_comp q)) f' := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst _ _) (v₂₂ := pullback.fst _ _) (h₃₁ := f)
      ?_ (pullback.hom_ext ?_ ?_) ?_
    · rw [commutativeModuleRestrictionToMonoidal, commutativeModuleRestrictionToMonoidal,
        pullback.lift_fst, pullback.lift_fst]
      refine IsPullback.paste_vert (h₂₁ := pullback.fst _ _)
        (IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := NMarked.cut)
          (h₂₂ := selfModule.toBase q) ?_ hg₁ (IsPullback.of_hasPullback _ _).flip)
        (IsPullback.of_hasPullback _ _)
      rw [hg₂]
      exact (IsPullback.of_hasPullback _ _).flip
    · simp only [Category.assoc, h₁, commutativeModuleRestrictionToMonoidal,
        pullback.lift_fst_assoc, pullback.lift_fst, reassoc_of% hg₁]
      exact congrArg (_ ≫ ·) pullback.condition
    · simp only [Category.assoc, h₂, commutativeModuleRestrictionToMonoidal, pullback.lift_snd, hg₂]
    · refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := NDelta.cut 1) (h₂₂ := q) ?_ h₁
        (IsPullback.of_hasPullback _ _).flip
      rw [h₂, hf]
      exact (IsPullback.of_hasPullback _ _).flip
  have h' := (IsPullback.of_hasPullback f'
    (selfTensored.toOperad (associativeMonoidal q))).flip.paste_horiz
      (IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩)
  rw [Category.comp_id] at h'
  exact ⟨h'.isoIsPullback _ _ h, h'.isoIsPullback_hom_snd _ _ h⟩

end functorModule

end InfinityCat

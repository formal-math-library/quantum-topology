import Canon.Lemmas.FurtherTheory.LinearFunctors.LinearSection
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroSection
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Pairs

/-!
# Linear endofunctors of a factor of a product

Let the monoidal infinity-category `A` be the product of `B` and `B'`.  By the projection `B` is a
module over `A`.  If the tensor product of `B'` keeps initial objects, then `b ↦ (b, 0)` is a linear
section of the projection, so the endofunctors of `B` that are linear over `A` are its objects.

## Main results

* `FurtherTheory.UnitValue.exists_linearSection`: the section.
* `FurtherTheory.UnitValue.exists_isEquivalence_cocontinuousLinearFunctors_of_isPullback`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor FurtherTheory.ModuleAlong
open LanglandsTheory.RankOne (isLeftTensored_leftModuleOfFunctor)

namespace FurtherTheory.UnitValue

variable {A B B' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {q' : B' ⟶ NDelta.{u} 1} {f : A ⟶ B} {f' : A ⟶ B'}

/-- Over each object of `A` there is one of `B`, as a module over `A`, with initial entries. -/
theorem exists_hasInitialEntries_module (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) (hB : HasSmallColimits.{w} (deltaUnderlying 1 q : SSet.{u}))
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T) (a : A _⦋0⦌) :
    ∃ z, (toAlgebra q f).app _ z = a ∧ HasInitialEntries p (toAlgebra q f) z := by
  have hM := isLeftTensored_leftModuleOfFunctor hp hq hf
  obtain ⟨T, hT⟩ := hq.exists_isMonoidalProduct
  obtain ⟨T', hT'⟩ := exists_isActionFunctor hM
  let S : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := isEquivalence_fibreSource_zero hp hq hf.1
  let g : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreMap f hf.1 _
  have h : AreNaturallyEquivalent (T' ≫ S) ((g ⊗ₘ S) ≫ T) :=
    areNaturallyEquivalent_action hp hf hT' hT
  obtain ⟨_, _, R, hR, hR'⟩ := id hS
  obtain ⟨o, ho⟩ := exists_isHomInitial_of_hasSmallColimits hB
  refine exists_hasInitialEntries hM hT' (fun b x hx => hS.isStronglyInitial_of_app ?_)
    (IsEquivalence.isStronglyInitial_app ⟨‹_›, ‹_›, S, hR'.symm, hR.symm⟩
      (isStronglyInitial_of_isHomInitial ho)) a
  refine isStronglyInitial_app_of_areNaturallyEquivalent (k := (b, x)) h.symm ?_
  have h' := isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits
    ((hqc T hT).2 (g.app _ b)) (hS.isStronglyInitial_app hx).isHomInitial)
  exact (congrArg (fun y => IsStronglyInitial (T.app _ (y, S.app _ x)))
    (SSet.const_app_vertex (g.app _ b) (S.app _ x))).mp h'

/-- The edge of an object of `B`, as a module over `A`, lies over a marked edge. -/
theorem arrow_comp_map (f : A ⟶ B) : arrow q f ≫ (ihom (Δ[1] : SSet.{u})).map q =
    toAlgebra q f ≫ f ≫ q ≫ NDelta.markedArrow := by
  rw [arrow, Category.assoc, selfTensored.ι_map, selfTensored.toBase, toAlgebra,
    pullback.condition_assoc, Category.assoc]

/-- The edge of an object of `B`, as a module over `A`, ends at the image of its family in `A`. -/
theorem arrow_comp_arrowEnd (f : A ⟶ B) : arrow q f ≫ arrowEnd B 1 = toAlgebra q f ≫ f := by
  rw [arrow, Category.assoc, toAlgebra, pullback.condition]
  rfl

variable (sq : IsPullback f f' q q') (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
  (hq' : IsDeltaMonoidal 1 q') (hf : IsMonoidalFunctor p q f) (hf' : IsMonoidalFunctor p q' f')

include sq hp hq hq' hf hf'

/-- **The projection of a product to a factor has a linear section**, the zero section. -/
theorem exists_linearSection
    (h : ∀ a, ∃ z, (toAlgebra q' f').app _ z = a ∧ HasInitialEntries p (toAlgebra q' f') z) :
    ∃ z : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor p (𝟙 A),
      IsLinearFunctor p (toAlgebra q f) (toAlgebra p (𝟙 A)) z ∧
        z ≫ source p (𝟙 A) ≫ f = source q f := by
  obtain ⟨s, -, hs, -, -, -, hsc, -⟩ := exists_zeroSection
    (isLeftTensored_leftModuleOfFunctor hp hq' hf') h
  have sq' := sq.map (ihom (Δ[1] : SSet.{u}))
  have hw : arrow q f ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (toAlgebra q f ≫ s ≫ arrow q' f') ≫ (ihom (Δ[1] : SSet.{u})).map q' := by
    rw [Category.assoc, Category.assoc, arrow_comp_map, arrow_comp_map, reassoc_of% hs,
      reassoc_of% sq.w]
  let k := sq'.lift _ _ hw
  have hk₀ : k ≫ (ihom (Δ[1] : SSet.{u})).map f = arrow q f := sq'.lift_fst _ _ hw
  have hk₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map f' = toAlgebra q f ≫ s ≫ arrow q' f' :=
    sq'.lift_snd _ _ hw
  have hk : k ≫ arrowEnd A 1 = toAlgebra q f := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, ← map_arrowEnd, reassoc_of% hk₀, arrow_comp_arrowEnd]
    · rw [Category.assoc, ← map_arrowEnd, reassoc_of% hk₁, arrow_comp_arrowEnd, reassoc_of% hs]
  have hr : Subcomplex.range k ≤ selfTensored p := selfTensored.range_le k (by
    rw [← hf.1, Functor.map_comp, reassoc_of% hk₀, arrow_comp_map, reassoc_of% hk]
    simp only [Category.assoc]) fun y => by
    rw [← hf.1]
    refine isCoCartesianEdge_comp_of_isPullback sq ?_ ?_
    · rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, hk₀]
      exact selfTensored.isCoCartesianEdge_vertex
        ((pullback.snd f (selfTensored.toOperad q)).app _ y)
    · rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, hk₁]
      exact selfTensored.isCoCartesianEdge_vertex
        ((toAlgebra q f ≫ s ≫ pullback.snd f' (selfTensored.toOperad q')).app _ y)
  let z : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor p (𝟙 A) :=
    pullback.lift (toAlgebra q f) (Subcomplex.lift k hr) (by
      rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, hk, Category.comp_id])
  have hz : z ≫ toAlgebra p (𝟙 A) = toAlgebra q f := pullback.lift_fst _ _ _
  have hzs : z ≫ source p (𝟙 A) = k ≫ arrowEnd A 0 := by
    rw [source, pullback.lift_snd_assoc, selfTensored.source, Subcomplex.lift_ι_assoc]
  have hz₀ : z ≫ source p (𝟙 A) ≫ f = source q f := by
    rw [reassoc_of% hzs, ← map_arrowEnd, reassoc_of% hk₀]
    exact Category.assoc _ _ _
  have hz₁ : z ≫ source p (𝟙 A) ≫ f' = toAlgebra q f ≫ s ≫ source q' f' := by
    rw [reassoc_of% hzs, ← map_arrowEnd, reassoc_of% hk₁]
    exact congrArg (toAlgebra q f ≫ s ≫ ·) (Category.assoc _ _ _)
  refine ⟨z, ⟨hz, fun e he => ?_⟩, hz₀⟩
  have hA := hp.isCoCartesianFibration
  obtain ⟨h₁, h₂⟩ := (hf.isCoCartesianEdge_module_iff hA hq.isCoCartesianFibration e).1 he
  refine ((isMonoidalFunctor_id p).isCoCartesianEdge_module_iff hA hA _).2 ⟨?_, ?_⟩
  · rwa [← NatTrans.comp_app_apply, hz]
  · refine (congrArg (IsCoCartesianEdge · _) hf.1).mp
      (isCoCartesianEdge_comp_of_isPullback sq ?_ ?_)
    · exact (congrArg (fun φ : _ ⟶ B => IsCoCartesianEdge q (φ.app _ e)) hz₀).mpr h₂
    · exact (congrArg (fun φ : _ ⟶ B' => IsCoCartesianEdge q' (φ.app _ e)) hz₁).mpr
        ((hf'.isCoCartesianEdge_module_iff hA hq'.isCoCartesianFibration _).1 (hsc _ h₁)).2

/-- **The endofunctors of a factor of a product that are linear over the product and preserve small
colimits are its objects**: taking the value at the unit is an equivalence. -/
theorem exists_isEquivalence_cocontinuousLinearFunctors_of_isPullback
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)
    (hB : HasSmallColimits.{w} (deltaUnderlying 1 q' : SSet.{u}))
    (hqc' : ∀ T, IsMonoidalProduct q' T → PreservesColimitsInEachVariable.{w} T) :
    ∃ (u₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌)
      (u : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌), IsMonoidalUnit q u ∧
        u.1 = (source q f).app _ u₀.1 ∧
          ∀ h : cocontinuousLinearFunctors.{w} p (toAlgebra q f) (toAlgebra q f) ≤
              linearFunctors p (toAlgebra q f) (toAlgebra q f),
            InfinityCat.IsEquivalence (Subcomplex.homOfLE h ≫
              linearFunctorsForget p (toAlgebra q f) (toAlgebra q f) ≫ SSet.evalAt _ u₀) := by
  obtain ⟨z, hz, hzf⟩ := exists_linearSection sq hp hq hq' hf hf'
    (exists_hasInitialEntries_module hp hq' hf' hB hqc')
  exact exists_isEquivalence_cocontinuousLinearFunctors_of_section hp hq hf hz hzf hqc

end FurtherTheory.UnitValue

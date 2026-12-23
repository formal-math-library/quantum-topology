import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroModule
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule
import Canon.Lemmas.FurtherNotions.SelfModule.TerminalAlgebra
import Canon.InfinityFoundations.SmallColimits

/-!
# The zero module

A symmetric monoidal infinity-category acts on the point, through its functor to the terminal one.
Every module has one linear functor to this module.

## Main results

* `InfinityCat.isCommutativeModule_zeroModule`, `InfinityCat.mono_lift_zeroModule`
* `InfinityCat.IsCommutativeModule.preservesColimits_of_isEquivalence_toPoint`
* `InfinityCat.IsCommutativeModule.exists_isCocontinuousModuleFunctor_zeroModule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FurtherNotions

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The infinity-category underlying a symmetric monoidal infinity-category is that of its monoidal
infinity-category. -/
theorem IsSymmetricMonoidal.exists_isEquivalence_deltaUnderlying (h : IsSymmetricMonoidal q) :
    ∃ e : (underlying q : SSet.{u}) ⟶ deltaUnderlying 1 (associativeMonoidal q),
      IsEquivalence e := by
  obtain ⟨c, -⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))
    (s := NDelta.pt fun _ : Fin 1 => ⦋1⦌) (v := NFin.pt 1) (ComposableArrows.ext₀ rfl)
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre q (NFin.pt.{u} 1)
  have hc := isEquivalence_of_isIso c.inv
  exact ⟨c.inv, hc⟩

/-- The infinity-category underlying a module is that of the left action of the monoidal
infinity-category. -/
theorem IsCommutativeModule.exists_isEquivalence_tensoredUnderlying
    (h : IsCommutativeModule q s r) :
    ∃ e : (tensoredUnderlying (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) : SSet.{u}) ⟶
      fibre s (NMarked.pt 0), IsEquivalence e := by
  have sq : IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hv₀ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₀, -⟩ := exists_fibre_iso_of_isPullback sq hv₀
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := h.isLeftTensored.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) : SSet.{u}) :=
    quasicategory_fibre _ _
  exact ⟨e₀.hom, isEquivalence_of_isIso _⟩

/-- The action on a module whose underlying infinity-category is a point preserves colimits. -/
theorem IsCommutativeModule.preservesColimits_of_isEquivalence_toPoint
    (h : IsCommutativeModule q s r)
    (hz : IsEquivalence (ZeroCategory.isTerminalPoint.from (fibre s (NMarked.pt 0) : SSet.{u})))
    (T : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) ⊗
      (tensoredUnderlying (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) : SSet.{u}) ⟶
          tensoredUnderlying (associativeMonoidal q)
            (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨e, he⟩ := h.exists_isEquivalence_tensoredUnderlying
  have hz' := he.comp hz
  rw [ZeroCategory.isTerminalPoint.hom_ext (e ≫ _) (ZeroCategory.isTerminalPoint.from _)] at hz'
  have := hz'.1
  have hA : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) := by
    have : InnerFibration (associativeMonoidal q) :=
      Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1))
        h.isSymmetricMonoidal.isCoCartesianFibration.1
    exact quasicategory_fibre _ _
  exact ⟨fun m => preservesSmallColimits_of_comp_isEquivalence hz'
      (ZeroCategory.preservesSmallColimits _),
    fun x => preservesSmallColimits_of_comp_isEquivalence hz'
      (ZeroCategory.preservesSmallColimits _)⟩

/-- The zero module consists of sets with a marked point and families of objects that act. -/
theorem mono_lift_zeroModule :
    Mono (lift (functorModule.toBase (𝟙 NFin.{u}) q) (functorModule.toAlgebra (𝟙 NFin.{u}) q)) := by
  have hp := isPullback_functorModule_of_isIso (q := q) (qB := 𝟙 NFin.{u}) (Category.comp_id _)
  refine ⟨fun f g h => hp.hom_ext ?_ ?_⟩
  · simpa only [comp_lift, lift_snd] using congrArg (· ≫ snd _ _) h
  · simpa only [comp_lift, lift_fst] using congrArg (· ≫ fst _ _) h

/-- The zero module is a module. -/
theorem isCommutativeModule_zeroModule (hq : IsSymmetricMonoidal q) :
    IsCommutativeModule q (functorModule.toBase (𝟙 NFin.{u}) q)
      (functorModule.toAlgebra (𝟙 NFin.{u}) q) :=
  isCommutativeModule_functorModule hq isSymmetricMonoidal_id
    ⟨Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩

/-- The infinity-category underlying the zero module is a point. -/
theorem isEquivalence_toPoint_functorModule (hq : IsSymmetricMonoidal q) :
    IsEquivalence (ZeroCategory.isTerminalPoint.from
      (fibre (functorModule.toBase (𝟙 NFin.{u}) q) (NMarked.pt 0) : SSet.{u})) :=
  isEquivalence_toPoint_zeroModule hq (isPullback_functorModule_of_isIso (Category.comp_id _))

/-- The point may be taken as the simplex with one vertex. -/
theorem isEquivalence_toPoint_iff {Z : SSet.{u}} :
    IsEquivalence (stdSimplex.isTerminalObj₀.from Z) ↔
      IsEquivalence (ZeroCategory.isTerminalPoint.from Z) := by
  let i := ZeroCategory.isTerminalPoint.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u})
  constructor <;> intro h
  · have := h.2.1
    exact (congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp
      (h.comp (isEquivalence_of_isIso i.inv))
  · have := h.2.1
    exact (congrArg IsEquivalence (stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
      (h.comp (isEquivalence_of_isIso i.hom))

/-- An infinity-category that is equivalent to the point is stable. -/
theorem isStableCategory_of_isEquivalence_toPoint {Z : SSet.{u}}
    (hz : IsEquivalence (ZeroCategory.isTerminalPoint.from Z)) : IsStableCategory Z := by
  obtain ⟨h₁, h₂, G, h₃, h₄⟩ := hz
  exact isStableCategory_of_isEquivalence (F := G) ⟨h₂, h₁, _, h₄.symm, h₃.symm⟩
    ZeroCategory.isStableCategory

/-- An infinity-category that is equivalent to the point has small colimits. -/
theorem hasSmallColimits_of_isEquivalence_toPoint {Z : SSet.{u}}
    (hz : IsEquivalence (ZeroCategory.isTerminalPoint.from Z)) : HasSmallColimits.{w} Z :=
  hz.hasSmallColimits_iff.2 ZeroCategory.isPresentable.1

/-- **Every module has a linear functor to the zero module that preserves small colimits.** -/
theorem IsCommutativeModule.exists_isCocontinuousModuleFunctor_zeroModule
    (h : IsCommutativeModule q s r) :
    ∃ F : M ⟶ functorModule (𝟙 NFin.{u}) q, IsCocontinuousModuleFunctor.{w} s r
      (functorModule.toBase (𝟙 NFin.{u}) q) (functorModule.toAlgebra (𝟙 NFin.{u}) q) F := by
  have hp := isPullback_functorModule_of_isIso (q := q) (qB := 𝟙 NFin.{u}) (Category.comp_id _)
  have hz := isEquivalence_toPoint_functorModule h.isSymmetricMonoidal
  have := hz.1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  refine ⟨hp.lift _ _ h.comp_eq, hp.lift_fst _ _ _, hp.lift_snd _ _ _, fun e he => ?_, ?_⟩
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      h.isSymmetricMonoidal.isCoCartesianFibration hp _).1 ?_
    exact (congrArg (fun φ : M ⟶ V => IsCoCartesianEdge q (φ.app _ e))
      (hp.lift_fst _ _ h.comp_eq)).mpr (h.isCoCartesianEdge_map _ he)
  · exact preservesSmallColimits_of_comp_isEquivalence hz (ZeroCategory.preservesSmallColimits _)

end InfinityCat

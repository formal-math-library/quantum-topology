import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# Functors of module categories over a commuting square

Monoidal functors `F : A ⟶ B` and `F' : A' ⟶ B'` make `B` a module category over `A` and `B'` one
over `A'`.  A monoidal functor `β : B ⟶ B'` over `φ : A ⟶ A'` gives a functor of module categories,
which is linear for `φ` the identity and a base change for `β` the identity.

## Main results

* `FurtherTheory.exists_moduleMap`, `FurtherTheory.moduleMap_ext`
* `FurtherTheory.isLinearFunctor_moduleMap`
* `FurtherTheory.isPullback_moduleMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat

namespace FurtherTheory

variable {A A' B B' : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {q' : B' ⟶ NDelta.{u} 1} {F : A ⟶ B}
  {F' : A' ⟶ B'} {φ : A ⟶ A'} {β : B ⟶ B'}

/-- A commuting square of functors, monoidal from `B` to `B'`, induces one of the modules. -/
theorem exists_moduleMap (hβ : IsMonoidalFunctor q q' β) (h : F ≫ β = φ ≫ F') :
    ∃ S : leftModuleOfFunctor q F ⟶ leftModuleOfFunctor q' F',
      S ≫ leftModuleOfFunctor.toAlgebra q' F' = leftModuleOfFunctor.toAlgebra q F ≫ φ ∧
        S ≫ leftModuleOfFunctor.arrow q' F' =
          leftModuleOfFunctor.arrow q F ≫ (ihom (Δ[1] : SSet.{u})).map β := by
  let K : leftModuleOfFunctor q F ⟶ (ihom (Δ[1] : SSet.{u})).obj B' :=
    leftModuleOfFunctor.arrow q F ≫ (ihom (Δ[1] : SSet.{u})).map β
  have h₁ : K ≫ (ihom (Δ[1] : SSet.{u})).map q' =
      (K ≫ arrowEnd B' 1 ≫ q') ≫ NDelta.markedArrow := by
    simp only [K, leftModuleOfFunctor.arrow, Category.assoc]
    rw [← Functor.map_comp, hβ.1, selfTensored.ι_map, reassoc_of% map_arrowEnd β 1,
      reassoc_of% hβ.1, selfTensored.toBase]
    rfl
  have h₂ : ∀ y, IsCoCartesianEdge q' (ihomEdge (K.app _ y)) := fun y => by
    change IsCoCartesianEdge q' (ihomEdge
      (((ihom (Δ[1] : SSet.{u})).map β).app _ ((leftModuleOfFunctor.arrow q F).app _ y)))
    rw [ihomEdge_map_app]
    exact hβ.2 _ (selfTensored.isCoCartesianEdge_vertex
      ((pullback.snd F (selfTensored.toOperad q)).app _ y))
  refine ⟨pullback.lift (pullback.fst _ _ ≫ φ) (Subcomplex.lift K (selfTensored.range_le K h₁ h₂))
    ?_, pullback.lift_fst _ _ _, ?_⟩
  · change _ = Subcomplex.lift K _ ≫ (selfTensored q').ι ≫ arrowEnd B' 1
    rw [Subcomplex.lift_ι_assoc, Category.assoc, ← h]
    simp only [K, leftModuleOfFunctor.arrow, Category.assoc]
    rw [map_arrowEnd, pullback.condition_assoc]
    rfl
  · rw [leftModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]

/-- There is at most one such functor of modules. -/
theorem moduleMap_ext {T : SSet.{u}} {S S' : T ⟶ leftModuleOfFunctor q' F'}
    (h : S ≫ leftModuleOfFunctor.toAlgebra q' F' = S' ≫ leftModuleOfFunctor.toAlgebra q' F')
    (h' : S ≫ leftModuleOfFunctor.arrow q' F' = S' ≫ leftModuleOfFunctor.arrow q' F') : S = S' := by
  refine pullback.hom_ext h ?_
  rw [← cancel_mono (selfTensored q').ι, Category.assoc, Category.assoc]
  exact h'

/-- A functor of modules over the identity of the acting infinity-category is linear. -/
theorem isLinearFunctor_moduleMap {p : A ⟶ NDelta.{u} 1} {G : A ⟶ B'}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration q') (hF : IsMonoidalFunctor p q F)
    (hG : IsMonoidalFunctor p q' G) (hβ : IsMonoidalFunctor q q' β)
    {S : leftModuleOfFunctor q F ⟶ leftModuleOfFunctor q' G}
    (h : S ≫ leftModuleOfFunctor.toAlgebra q' G = leftModuleOfFunctor.toAlgebra q F)
    (h' : S ≫ leftModuleOfFunctor.source q' G = leftModuleOfFunctor.source q F ≫ β) :
    IsLinearFunctor p (leftModuleOfFunctor.toAlgebra q F)
      (leftModuleOfFunctor.toAlgebra q' G) S := by
  refine ⟨h, fun e he => ?_⟩
  obtain ⟨h₁, h₂⟩ := (hF.isCoCartesianEdge_module_iff hp hq e).1 he
  refine (hG.isCoCartesianEdge_module_iff hp hq' _).2 ⟨?_, ?_⟩
  · rwa [← NatTrans.comp_app_apply, h]
  · rw [← NatTrans.comp_app_apply, h', NatTrans.comp_app_apply]
    exact hβ.2 _ h₂

/-- A functor of modules that keeps the marked edges is a base change. -/
theorem isPullback_moduleMap {G : A' ⟶ B} (hF : F = φ ≫ G)
    {S : leftModuleOfFunctor q F ⟶ leftModuleOfFunctor q G}
    (h : S ≫ leftModuleOfFunctor.toAlgebra q G = leftModuleOfFunctor.toAlgebra q F ≫ φ)
    (h' : S ≫ leftModuleOfFunctor.arrow q G = leftModuleOfFunctor.arrow q F) :
    IsPullback S (leftModuleOfFunctor.toAlgebra q F) (leftModuleOfFunctor.toAlgebra q G) φ := by
  refine IsPullback.of_right ?_ h (IsPullback.of_hasPullback G (selfTensored.toOperad q)).flip
  have e : S ≫ pullback.snd _ _ = pullback.snd F (selfTensored.toOperad q) := by
    rw [← cancel_mono (selfTensored q).ι, Category.assoc]
    exact h'
  rw [e, ← hF]
  exact (IsPullback.of_hasPullback F (selfTensored.toOperad q)).flip

end FurtherTheory

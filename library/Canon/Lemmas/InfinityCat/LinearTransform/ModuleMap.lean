import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration

/-!
# Tensored infinity-categories along monoidal functors

A monoidal functor `h : B ⟶ E` carries the edges that make up `B`, as tensored over itself, to
such edges of `E`.  So for a monoidal functor `f : A ⟶ B` it gives a map from `B`, as tensored
over `A`, to `E`, as tensored over `A` through `f ≫ h`, which lies over `A` and preserves the
coCartesian edges over `N(Δᵒᵖ)`.

## Main results

* `InfinityCat.IsMonoidalFunctor.exists_moduleMap`: the map of tensored infinity-categories.
* `InfinityCat.IsMonoidalFunctor.isCoCartesianEdge_moduleMap`: it preserves coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {h : B ⟶ E} (f : A ⟶ B)

namespace IsMonoidalFunctor

/-- A monoidal functor `h : B ⟶ E` induces a map from `B`, as tensored over `A` through `f`, to
`E`, as tensored over `A` through `f ≫ h`. -/
theorem exists_moduleMap (hh : IsMonoidalFunctor qB qE h) :
    ∃ φ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qE (f ≫ h),
      φ ≫ leftModuleOfFunctor.toAlgebra qE (f ≫ h) = leftModuleOfFunctor.toAlgebra qB f ∧
        φ ≫ leftModuleOfFunctor.arrow qE (f ≫ h) =
          leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map h := by
  let σ := leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map h
  have hσ₁ : σ ≫ arrowEnd E 1 = leftModuleOfFunctor.toAlgebra qB f ≫ f ≫ h := by
    rw [Category.assoc, map_arrowEnd, leftModuleOfFunctor.arrow, Category.assoc,
      leftModuleOfFunctor.toAlgebra, ← Category.assoc (pullback.fst _ _), pullback.condition,
      Category.assoc]
    rfl
  have hle : Subcomplex.range σ ≤ selfTensored qE := by
    refine selfTensored.range_le σ ?_ fun y => ?_
    · rw [Category.assoc, ← Functor.map_comp, hh.1, leftModuleOfFunctor.arrow, Category.assoc,
        selfTensored.ι_map, reassoc_of% hσ₁, hh.1]
      simp only [← Category.assoc]
      refine congrArg (· ≫ NDelta.markedArrow) ?_
      rw [leftModuleOfFunctor.toAlgebra, selfTensored.toBase, pullback.condition]
      simp only [Category.assoc]
    · change IsCoCartesianEdge qE (ihomEdge (((ihom (Δ[1] : SSet.{u})).map h).app _
        ((leftModuleOfFunctor.arrow qB f).app _ y)))
      rw [ihomEdge_ihomMap]
      exact hh.2 _ (selfTensored.isCoCartesianEdge_vertex
        ((pullback.snd f (selfTensored.toOperad qB)).app _ y))
  refine ⟨pullback.lift (leftModuleOfFunctor.toAlgebra qB f) (Subcomplex.lift σ hle) ?_,
    pullback.lift_fst _ _ _, ?_⟩
  · change _ = Subcomplex.lift σ hle ≫ (selfTensored qE).ι ≫ arrowEnd E 1
    rw [← Category.assoc (Subcomplex.lift σ hle), Subcomplex.lift_ι, hσ₁]
  · rw [leftModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]

variable {f} {φ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qE (f ≫ h)}
  (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE (f ≫ h) = leftModuleOfFunctor.toAlgebra qB f)
  (hφa : φ ≫ leftModuleOfFunctor.arrow qE (f ≫ h) =
    leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map h)

omit hφ in
include hφa in
/-- The map of tensored infinity-categories applies the functor to marked sources. -/
theorem moduleMap_source : φ ≫ leftModuleOfFunctor.source qE (f ≫ h) =
    leftModuleOfFunctor.source qB f ≫ h := by
  have := congrArg (· ≫ arrowEnd E 0) hφa
  simp only [Category.assoc, map_arrowEnd, leftModuleOfFunctor.arrow] at this
  simpa only [leftModuleOfFunctor.source, selfTensored.source, Category.assoc] using this

include hφ hφa in
/-- The map of tensored infinity-categories preserves coCartesian edges. -/
theorem isCoCartesianEdge_moduleMap (hh : IsMonoidalFunctor qB qE h)
    (hf : IsMonoidalFunctor p qB f) (hp : IsCoCartesianFibration p)
    (hB : IsCoCartesianFibration qB) (hE : IsCoCartesianFibration qE)
    {e : (leftModuleOfFunctor qB f) _⦋1⦌}
    (he : IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra qB f ≫ p) e) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra qE (f ≫ h) ≫ p) (φ.app _ e) := by
  obtain ⟨hA, hs⟩ := (hf.isCoCartesianEdge_module_iff hp hB e).1 he
  refine leftModuleOfFunctor.isCoCartesianEdge_of_components hE ?_ ?_
  · rwa [← NatTrans.comp_app_apply, hφ]
  · rw [← NatTrans.comp_app_apply, moduleMap_source hφa, NatTrans.comp_app_apply]
    exact hh.2 _ hs

end IsMonoidalFunctor

end InfinityCat

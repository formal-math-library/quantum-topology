import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.LeftTensored.SelfTensored
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The action of a monoidal infinity-category on itself, from its diagram

Let `p` be a monoidal infinity-category.  Its pullback along the removal of the marked vertex is a
coCartesian fibration over a cylinder, and the map that this fibration amounts to is the action of
`p` on itself.  So the diagram of infinity-categories of a symmetric monoidal infinity-category
gives its action on itself too.

## Main definitions and results

* `InfinityCat.NDelta.skipMarked`: the removal of the marked vertex.
* `InfinityCat.isAssociatedMap_toOperad`
* `InfinityCat.isAssociatedMap_toOperad_of_isClassifyingEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (uncurry curry_uncurry uncurry_curry uncurry_natural_left
  uncurry_natural_right curry_natural_left curry_natural_right)

namespace InfinityCat

open coCartesianArrowsOver

/-- The removal of the marked vertex, as a map of two variables. -/
noncomputable def NDelta.skipMarked : NDelta.{u} 1 ⊗ Δ[1] ⟶ NDelta.{u} 1 :=
  nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _)

/-- The edges that forget the marked vertex are those of its removal. -/
theorem NDelta.uncurry_markedArrow :
    uncurry NDelta.markedArrow.{u} = (β_ _ _).hom ≫ NDelta.skipMarked := by
  rw [NDelta.markedArrow, uncurry_curry]
  exact congrArg (· ≫ NDelta.skipMarked.{u}) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (by simp))

variable {C E : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]} {a : E ⟶ C}

/-- **The action of a monoidal infinity-category on itself** is associated to its pullback along the
removal of the marked vertex. -/
theorem isAssociatedMap_toOperad (hp : IsCoCartesianFibration p)
    (sq : IsPullback a P p NDelta.skipMarked) :
    IsAssociatedMap P p (selfTensored.toOperad p) := by
  have := quasicategory_nDelta_one.{u}
  have hP := hp.of_isPullback sq
  let g := cylinderArrows (NDelta.{u} 1)
  have hg : g ≫ (ihom (Δ[1] : SSet.{u})).map NDelta.skipMarked = NDelta.markedArrow := by
    rw [← curry_natural_right, ← NDelta.uncurry_markedArrow, curry_uncurry]
  have hedge : ∀ e : E _⦋1⦌, IsCoCartesianEdge p (a.app _ e) ↔ IsCoCartesianEdge P e :=
    fun e => Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq e
  -- the arrows of `E` as arrows of `C`
  let k : transportArrows P ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    arrow P g ≫ (ihom (Δ[1] : SSet.{u})).map a
  have hk : k ≫ (ihom (Δ[1] : SSet.{u})).map p = transportArrows.proj P ≫ NDelta.markedArrow := by
    rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc, arrow_map,
      Category.assoc, hg]
  have hk₁ : k ≫ arrowEnd C 1 ≫ p = transportArrows.proj P := by
    rw [← map_arrowEnd, reassoc_of% hk, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  let m : transportArrows P ⟶ (selfTensored p : SSet.{u}) :=
    Subcomplex.lift k (selfTensored.range_le k (by rw [hk, hk₁]) fun y => by
      rw [NatTrans.comp_app_apply, ihomEdge_ihomMap, hedge]
      exact isCoCartesianEdge_arrow y)
  have hm : m ≫ (selfTensored p).ι = k := Subcomplex.lift_ι _ _
  have hmp : m ≫ selfTensored.toBase p = transportArrows.proj P := by
    rw [selfTensored.toBase, selfTensored.toOperad, Category.assoc, reassoc_of% hm, hk₁]
  -- the arrows of `C` as arrows of `E`
  have hl : uncurry (selfTensored p).ι ≫ p =
      ((β_ _ _).hom ≫ selfTensored.toBase p ▷ Δ[1]) ≫ NDelta.skipMarked := by
    rw [← uncurry_natural_right, selfTensored.ι_map, uncurry_natural_left,
      NDelta.uncurry_markedArrow, BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
  let l := sq.lift _ _ hl
  obtain ⟨σ, hσ, hσ'⟩ := exists_lift (p := P) (g := g) (selfTensored.toBase p) l (by
    rw [sq.lift_snd, uncurry_natural_left, uncurry_curry,
      BraidedCategory.braiding_naturality_right]) fun x => by
    rw [← hedge, ← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst, ← ihomEdge_app]
    exact selfTensored.isCoCartesianEdge_vertex x
  have hσk : σ ≫ k = (selfTensored p).ι := by
    rw [← Category.assoc, hσ', ← curry_natural_right, sq.lift_fst, curry_uncurry]
  have hσm : σ ≫ m = 𝟙 _ := by
    rw [← cancel_mono (selfTensored p).ι, Category.assoc, hm, hσk, Category.id_comp]
  have hmσ : m ≫ σ = 𝟙 _ := by
    refine pullback.hom_ext ((cancel_mono (coCartesianArrows P).ι).1 ?_) ?_
    · rw [Category.assoc, Category.assoc, hσ', Category.id_comp]
      refine (curry_natural_left _ _).symm.trans ((MonoidalClosed.curry_eq_iff _ _).2
        (sq.hom_ext ?_ ?_))
      · rw [Category.assoc, sq.lift_fst, ← uncurry_natural_left, hm, uncurry_natural_right]
      · rw [Category.assoc, sq.lift_snd, ← uncurry_natural_right, arrow_map, uncurry_natural_left,
          uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, hmp,
          BraidedCategory.braiding_naturality_right]
    · rw [Category.assoc, hσ, hmp, Category.id_comp]
  have : IsIso m := ⟨σ, hmσ, hσm⟩
  -- the last part
  have h₁ : (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1) ≫ NDelta.skipMarked = 𝟙 _ := by
    rw [Category.assoc, ← map_arrowEnd, reassoc_of% hg, NDelta.markedArrow_arrowEnd_one]
  have sq₁ := (isPullback_lastPart P).paste_horiz sq
  rw [h₁] at sq₁
  have : IsIso ((lastPart P).ι ≫ a) := sq₁.isIso_fst_of_isIso
  have hM := isCoCartesianFibration_proj (g := g) hP
  have hL := isCoCartesianFibration_lastPart hP
  have := hp.1
  have := hM.1
  have := hL.1
  have := quasicategory_of_innerFibration (transportArrows.proj P)
  have := quasicategory_of_innerFibration (lastPart.proj P)
  refine ⟨m, (lastPart P).ι ≫ a, (isEquivalence_of_isIso m).isEquivalenceOver hM
    (selfTensored.isCoCartesianFibration_toBase hp) hmp,
      (isEquivalence_of_isIso _).isEquivalenceOver hL hp (sq₁.w.trans (Category.comp_id _)), ?_⟩
  have h₂ : m ≫ selfTensored.toOperad p = transportArrows.target P ≫ (lastPart P).ι ≫ a := by
    rw [selfTensored.toOperad, reassoc_of% hm, reassoc_of% transportArrows.target_ι, Category.assoc,
      map_arrowEnd, Category.assoc]
  rw [h₂]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- The action of a monoidal infinity-category on itself is its action along the identity. -/
theorem IsAssociatedMap.toAlgebra_id (h : IsAssociatedMap P p (selfTensored.toOperad p))
    (hP : IsCoCartesianFibration P) :
    IsAssociatedMap P p (leftModuleOfFunctor.toAlgebra p (𝟙 C)) := by
  have := quasicategory_nDelta_one.{u}
  let s : leftModuleOfFunctor p (𝟙 C) ⟶ (selfTensored p : SSet.{u}) := pullback.snd _ _
  have hs : s ≫ selfTensored.toOperad p = leftModuleOfFunctor.toAlgebra p (𝟙 C) :=
    pullback.condition.symm.trans (Category.comp_id _)
  have hi : inv s ≫ leftModuleOfFunctor.toAlgebra p (𝟙 C) = selfTensored.toOperad p := by
    rw [← hs, IsIso.inv_hom_id_assoc]
  have hp := h.isCoCartesianFibration hP
  have hT := selfTensored.isCoCartesianFibration_toBase hp
  have hA : IsCoCartesianFibration (leftModuleOfFunctor.toAlgebra p (𝟙 C) ≫ p) := by
    rw [← hs, Category.assoc]
    exact hT.of_isPullback (IsPullback.of_horiz_isIso
      (⟨(Category.comp_id _).symm⟩ : CommSq s (s ≫ selfTensored.toBase p) _ (𝟙 _)))
  have := hp.1
  have := hT.1
  have := hA.1
  have := quasicategory_of_innerFibration (selfTensored.toBase p)
  have := quasicategory_of_innerFibration (leftModuleOfFunctor.toAlgebra p (𝟙 C) ≫ p)
  refine (h.iff_exists_isEquivalenceOver hP).2 ⟨inv s, 𝟙 _, (isEquivalence_of_isIso
    (inv s)).isEquivalenceOver hT hA (by rw [← Category.assoc, hi]),
      CatTransfer.isEquivalenceOver_refl _, ?_⟩
  rw [hi, Category.comp_id]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- The removal of the marked vertex, as a map of the pointed sets of cells. -/
noncomputable abbrev NDelta.skipMarkedCells : NDelta.{u} 1 ⊗ Δ[1] ⟶ NFin.{u} :=
  NDelta.skipMarked ≫ NDelta.cut.{u} 1

/-- **The action of a symmetric monoidal infinity-category on itself** is associated to the elements
of its diagram over the removal of the marked vertex. -/
theorem isAssociatedMap_toOperad_of_isClassifyingEquivalence {D : SSet.{u}} {q : D ⟶ NFin.{u}}
    {φ : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u}} {c : catElements φ ⟶ D}
    (h : IsClassifyingEquivalence φ q c) :
    IsAssociatedMap
      (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map NDelta.skipMarkedCells ≫ φ))
      (associativeMonoidal q) (selfTensored.toOperad (associativeMonoidal q)) := by
  have := quasicategory_nDelta_one.{u}
  have sqp := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have sqP := IsPullback.of_hasPullback q NDelta.skipMarkedCells.{u}
  have hp : IsCoCartesianFibration (associativeMonoidal q) := h.1.of_isPullback sqp
  obtain ⟨e, -, he⟩ := h.2.exists_baseChange (isCoCartesianFibration_catElementsProj _) h.1
    (isPullback_elementsPull CatObj.forget NDelta.skipMarkedCells.{u} φ) sqP
  refine (isAssociatedMap_toOperad hp (a := sqp.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ NDelta.skipMarked) (by rw [pullback.condition, Category.assoc])) ?_
      ).of_isEquivalenceOver he (isCoCartesianFibration_catElementsProj _)
  exact IsPullback.of_right (by rw [sqp.lift_fst]; exact sqP) (sqp.lift_snd _ _ _) sqp

end InfinityCat

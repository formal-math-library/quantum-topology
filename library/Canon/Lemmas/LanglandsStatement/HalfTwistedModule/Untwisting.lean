import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CommutativeModuleEquivalence
import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.Submodule

/-!
# Untwisting half-twisted D-modules as modules over complexes

If half-twisted D-modules pull back along a map to the gerbe of square roots by an equivalence, they
are equivalent to the sheaves on the source of the map as modules over complexes.

See more: Gaitsgory and others, *Proof of the geometric Langlands conjecture I*, (1.1).

## Main results

* `LanglandsStatement.halfTwistedModule.exists_isEquivalence_of_pullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Untwisting as modules over complexes**: a map to the gerbe along which half-twisted D-modules
pull back by an equivalence gives an equivalence of modules, which pulls back the marked
entries. -/
theorem halfTwistedModule.exists_isEquivalence_of_pullback {Y : Prestack k}
    (g : Y ⟶ (squareRootGerbe L).deRham)
    (hg : InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ Prestack.underlyingPullback g)) :
    ∃ Θ : (halfTwistedModule L : SSet.{u + 1}) ⟶ Prestack.sheafModule Y,
      InfinityCat.IsEquivalence Θ ∧
        IsCocontinuousModuleFunctor.{u} (halfTwistedModule.toBase L) (halfTwistedModule.toAlgebra L)
          (functorModule.toBase _ _) (functorModule.toAlgebra _ _) Θ ∧
        Θ ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫ arrowEnd _ 0 =
          (halfTwistedModule L).ι ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫
            arrowEnd _ 0 ≫ Prestack.pullback g := by
  have : Quasicategory (NMarked.{u + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Z := (squareRootGerbe L).deRham
  have hV := Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k)
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have hY := Prestack.isSymmetricMonoidal_qcohProj hq Y
  have hfZ := Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Z)
  have hfY := Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Y)
  have hh := Prestack.isSymMonFunctor_pullback hq g
  have e : Prestack.pullback (Prestack.toPoint Z) ≫ Prestack.pullback g =
      Prestack.pullback (Prestack.toPoint Y) := by
    rw [← Prestack.pullback_comp]
    exact congrArg Prestack.pullback
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w g.hom)))
  let Θ : (halfTwistedModule L : SSet.{u + 1}) ⟶ Prestack.sheafModule Y :=
    (halfTwistedModule L).ι ≫ functorModule.map hh e
  have hs : Θ ≫ functorModule.toBase _ _ = halfTwistedModule.toBase L :=
    (Category.assoc _ _ _).trans (congrArg _ (functorModule.map_toBase hh e))
  have hr : Θ ≫ functorModule.toAlgebra _ _ = halfTwistedModule.toAlgebra L :=
    (Category.assoc _ _ _).trans (congrArg _ (functorModule.map_toAlgebra hh e))
  have hc : ∀ x, IsCoCartesianEdge (halfTwistedModule.toBase L) x →
      IsCoCartesianEdge (functorModule.toBase (Prestack.qcohProj Y)
        (Prestack.pullback (Prestack.toPoint Y))) (Θ.app _ x) := fun x hx =>
    functorModule.isCoCartesianEdge_map hh e hV hZ hY hfZ hfY (isCoCartesianEdge_of_fullSubfamily
      (isCommutativeModule_sheafModule Z).isCoCartesianFibration
      halfTwistedModule.isPushforwardClosed hx)
  have hΘ : Θ ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫ arrowEnd _ 0 =
      (halfTwistedModule L).ι ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫
        arrowEnd _ 0 ≫ Prestack.pullback g := by
    simp only [Θ, functorModule.map, Limits.pullback.lift_fst_assoc, Category.assoc,
      selfModule.map_arrow_assoc, map_arrowEnd]
  obtain ⟨o, ho, hoι⟩ := halfTwistedModule.exists_isEquivalence_underlying (L := L)
  let S := functorModuleFamily (Prestack.qcohProj Y) (Prestack.pullback (Prestack.toPoint Y)) 0
  have hS : InfinityCat.IsEquivalence S := isEquivalence_functorModuleFamily_zero hV hY hfY
  have hSι : S ≫ (Prestack.QCoh Y).ι = (fibre _ (NMarked.pt.{u + 1} 0)).ι ≫
      Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫ arrowEnd _ 0 := functorModuleFamily_zero_ι _ _
  have sq : fibreMap Θ hs (NMarked.pt 0) ≫ S =
      o ≫ (halfTwisted L).ι ≫ Prestack.underlyingPullback g := by
    refine (cancel_mono (Prestack.QCoh Y).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hSι).trans ?_)
    have h₁ : Prestack.underlyingPullback g ≫ (Prestack.QCoh Y).ι =
      (Prestack.QCoh Z).ι ≫ Prestack.pullback g := Subcomplex.lift_ι _ _
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% hoι, fibreMap,
      Subcomplex.lift_ι_assoc, Category.assoc, hΘ]
  have h₀ := IsEquivalence.of_comp_right hS (sq ▸ ho.comp hg)
  have := h₀.1
  have := h₀.2.1
  exact ⟨Θ, halfTwistedModule.isCommutativeModule.isEquivalence_of_underlying
    (isCommutativeModule_sheafModule Y) hr hs hc h₀,
    ⟨hr, hs, hc, h₀.preservesSmallColimits⟩, hΘ⟩

end LanglandsStatement

end

import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Lemmas.FurtherNotions.ModuleUnit.Underlying
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors

/-!
# Bilinear functors to the zero module

A symmetric monoidal infinity-category acts on the point.  Every two modules over it have a
bilinear functor to that module, and if this exhibits their tensor product, then the tensor product
is zero.

## Main results

* `InfinityCat.exists_isBilinearFunctor_zeroModule`
* `InfinityCat.IsUniversalBilinear.isEquivalence_toPoint`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- All maps to an infinity-category that is equivalent to the point are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isEquivalence_toPoint {X Z : SSet.{u}}
    (hZ : IsEquivalence (ZeroCategory.isTerminalPoint.from Z)) (f g : X ⟶ Z) :
    AreNaturallyEquivalent f g := by
  obtain ⟨_, -, G, h, -⟩ := hZ
  have key : ∀ f : X ⟶ Z, AreNaturallyEquivalent f (ZeroCategory.isTerminalPoint.from X ≫ G) :=
    fun f => by
      rw [ZeroCategory.isTerminalPoint.hom_ext (ZeroCategory.isTerminalPoint.from X)
        (f ≫ ZeroCategory.isTerminalPoint.from Z), Category.assoc]
      simpa only [Category.comp_id] using h.comp_left f
  exact (key f).trans (key g).symm

variable {V N M T T' : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {sT' : T' ⟶ NMarked.{u} Unit} {rT' : T' ⟶ V}

/-- The zero module has the point as underlying infinity-category. -/
theorem isEquivalence_toPoint_zeroModule (hq : IsSymmetricMonoidal q)
    (h : IsPullback rT sT q NMarked.collapse) :
    IsEquivalence (ZeroCategory.isTerminalPoint.from (fibre sT (NMarked.pt 0) : SSet.{u})) := by
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NFin.pt 0)
  obtain ⟨F, -, -, -, G, -, -⟩ := hq.segal 0
  let x : nerve PUnit.{u + 1} ⟶ (fibre q (NFin.pt 0) : SSet.{u}) := Pi.lift (fun i => i.elim0) ≫ G
  have e : IsEquivalence (ZeroCategory.isTerminalPoint.from (fibre q (NFin.pt 0) : SSet.{u})) := by
    refine ⟨inferInstance, inferInstance, x, hq.areNaturallyEquivalent_fibre_zero _ _, ?_⟩
    rw [ZeroCategory.isTerminalPoint.hom_ext (x ≫ _) (𝟙 _)]
    exact areNaturallyEquivalent_refl _
  have : InnerFibration sT := ⟨MorphismProperty.of_isPullback h InnerFibration.mem⟩
  have := quasicategory_fibre sT (NMarked.pt.{u} (ι := Unit) 0)
  have hp : NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) 0) = NFin.pt 0 :=
    ComposableArrows.ext₀ rfl
  rw [ZeroCategory.isTerminalPoint.hom_ext (ZeroCategory.isTerminalPoint.from _)
    ((fibreIsoOfIsPullback h (NMarked.pt 0)).hom ≫ ZeroCategory.isTerminalPoint.from _)]
  refine (isEquivalence_of_isIso _).comp ?_
  exact hp ▸ e

/-- **Every two modules have a bilinear functor to the zero module.** -/
theorem exists_isBilinearFunctor_zeroModule (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) (h : IsPullback rT sT q NMarked.collapse) :
    ∃ P : modulePairs sN rN sM rM ⟶ T, modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P := by
  have hc : ∀ φ : Fin 2 → Option Unit,
      NMarked.relabel φ ≫ NMarked.collapse = NMarked.collapse.{u} := fun φ =>
    congrArg nerveMap (MarkedFin.relabel_collapse φ)
  have hw : bilinearDomain.toAlgebra sN rN sM rM ≫ q =
      (bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth) ≫
        NMarked.collapse := by
    rw [bilinearDomain.toAlgebra, Category.assoc, hN.comp_eq, ← Category.assoc,
      bilinearDomain.fstVar_comp, Category.assoc, Category.assoc, hc, hc]
  have hZ := isEquivalence_toPoint_zeroModule hN.isSymmetricMonoidal h
  have := hZ.1
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have := quasicategory_fibre sN (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sM (NMarked.pt.{u} (ι := Unit) 0)
  obtain ⟨-, -, G, -, -⟩ := id hZ
  refine ⟨h.lift _ _ hw, modulePairs.isBilinearFunctor_iff.2 ⟨h.lift_fst _ _ hw, h.lift_snd _ _ hw,
    fun e he => ?_, ZeroCategory.isTerminalPoint.from _ ≫ G, ⟨fun m => ?_, fun n => ?_⟩,
    areNaturallyEquivalent_of_isEquivalence_toPoint hZ _ _⟩⟩
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      hN.isSymmetricMonoidal.isCoCartesianFibration h _).1 ?_
    refine (congrArg (fun φ : modulePairs sN rN sM rM ⟶ V => IsCoCartesianEdge q (φ.app _ e))
      (h.lift_fst _ _ hw)).mpr (hN.isCoCartesianEdge_map _ ?_)
    exact ((bilinearDomain.isCoCartesianEdge_toBase_iff hN.comp_eq hN.isCoCartesianFibration
      hN.isCoCartesianEdge_map hM e).1 he).1
  · exact FurtherNotions.preservesSmallColimits_of_comp_isEquivalence hZ
      (ZeroCategory.preservesSmallColimits _)
  · exact FurtherNotions.preservesSmallColimits_of_comp_isEquivalence hZ
      (ZeroCategory.preservesSmallColimits _)

/-- **If the zero module is the tensor product of two modules, every tensor product of them is
zero.** -/
theorem IsUniversalBilinear.isEquivalence_toPoint {P : modulePairs sN rN sM rM ⟶ T}
    (hP : IsUniversalBilinear.{w} q sN rN sM rM sT rT P)
    (h : IsPullback rT sT q NMarked.collapse) {P' : modulePairs sN rN sM rM ⟶ T'}
    (hP' : IsUniversalBilinear.{w} q sN rN sM rM sT' rT' P') :
    IsEquivalence (ZeroCategory.isTerminalPoint.from (fibre sT' (NMarked.pt 0) : SSet.{u})) := by
  obtain ⟨F, hF, -, he⟩ := hP'.exists_isEquivalence_underlying hP
  rw [ZeroCategory.isTerminalPoint.hom_ext (ZeroCategory.isTerminalPoint.from _)
    (fibreMap F hF (NMarked.pt 0) ≫ ZeroCategory.isTerminalPoint.from _)]
  exact he.comp (isEquivalence_toPoint_zeroModule hP.1.1.isSymmetricMonoidal h)

end InfinityCat

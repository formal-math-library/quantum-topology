import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian

/-!
# Bilinear functors after a linear functor in the first variable

A colimit-preserving linear functor of the first modules followed by a bilinear functor that
preserves small colimits in each variable is again one: over the empty set it is the functor of
two variables after the underlying functor in the first.

## Main results

* `InfinityCat.modulePairs.IsBilinearFunctor.comp_mapFst`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V N M N' T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- Precomposition in the first variable with a functor preserving small colimits keeps the
preservation in each variable. -/
theorem PreservesColimitsInEachVariable.whiskerRight_comp {X X' Y Z : SSet.{u}}
    {G : X' ⊗ Y ⟶ Z} (hG : PreservesColimitsInEachVariable.{w} G) {F : X ⟶ X'}
    (hF : SSet.PreservesSmallColimits.{w} F) :
    PreservesColimitsInEachVariable.{w} ((F ▷ Y) ≫ G) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have h := PresentableObj.preservesSmallColimits_comp hF (hG.1 y)
    rwa [comp_lift_assoc, Category.comp_id, comp_const, ← Category.id_comp F,
      ← lift_whiskerRight_assoc] at h
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hG.2 _

/-- **A linear functor followed in the first variable by a bilinear one is bilinear.** -/
theorem modulePairs.IsBilinearFunctor.comp_mapFst {P : modulePairs sN' rN' sM rM ⟶ T}
    (hP : modulePairs.IsBilinearFunctor.{w} sN' rN' sM rM sT rT P)
    (hNs : rN ≫ q = sN ≫ NMarked.collapse) (hNc : IsCoCartesianFibration sN)
    (hNr : ∀ e : N _⦋1⦌, IsCoCartesianEdge sN e → IsCoCartesianEdge q (rN.app _ e))
    (hM : IsCommutativeModule q sM rM) (hN' : rN' ≫ q = sN' ≫ NMarked.collapse)
    {F : N ⟶ N'} (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN)
    (hF : IsCocontinuousModuleFunctor.{w} sN rN sN' rN' F) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT
      (bilinearDomain.mapFst sM rM F hs hr ≫ P) := by
  obtain ⟨-, _, hFc, hFf⟩ := hF
  obtain ⟨hPr, hPs, hPc, H, hH, hHP⟩ := modulePairs.isBilinearFunctor_iff.1 hP
  refine modulePairs.isBilinearFunctor_iff.2
    ⟨by rw [Category.assoc, hPr, bilinearDomain.mapFst_toAlgebra],
    by rw [Category.assoc, hPs, bilinearDomain.mapFst_toBase_assoc],
    fun e he => hPc _ (bilinearDomain.isCoCartesianEdge_mapFst hNs hNc hNr hM hs hr hN' hFc he),
    (fibreMap F hs (NMarked.pt 0) ▷ _) ≫ H, hH.whiskerRight_comp hFf, ?_⟩
  have h := hHP.comp_left
    (fibreMap (bilinearDomain.mapFst sM rM F hs hr)
      (bilinearDomain.mapFst_toBase sM rM F hs hr) (NMarked.pt 0))
  have e := congrArg (· ≫ H) (bilinearDomain.fibreMap_mapFst_ends sM rM F hs hr)
  simp only [Category.assoc] at e
  exact (congrArg (AreNaturallyEquivalent _) e).mp h

end InfinityCat

import Canon.InfinityCat.PrL
import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.BilinearDomain.Transformation

/-!
# Composites and left adjoints as colimit-preserving linear functors

A colimit-preserving linear functor followed by another is again one: coCartesian edges go to
coCartesian edges, and over the empty set the functors of underlying infinity-categories compose.
A left adjoint over the marked sets and the algebra that keeps coCartesian edges is one as well,
its functor of underlying infinity-categories having a right adjoint.

## Main results

* `InfinityCat.IsCocontinuousModuleFunctor.comp`
* `InfinityCat.Adjunction.IsOver.isCocontinuousModuleFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {V N T E : SSet.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

/-- **The composite of two colimit-preserving linear functors is one.** -/
theorem IsCocontinuousModuleFunctor.comp {F : N ⟶ T} {G : T ⟶ E}
    (hF : IsCocontinuousModuleFunctor.{w} sN rN sT rT F)
    (hG : IsCocontinuousModuleFunctor.{w} sT rT sE rE G) :
    IsCocontinuousModuleFunctor.{w} sN rN sE rE (F ≫ G) := by
  obtain ⟨hFr, hFs, hFc, hFf⟩ := hF
  obtain ⟨hGr, hGs, hGc, hGf⟩ := hG
  refine ⟨by rw [Category.assoc, hGr, hFr], by rw [Category.assoc, hGs, hFs],
    fun e he => hGc _ (hFc e he), ?_⟩
  have h : fibreMap (p := sN) (q := sE) (F ≫ G) (by rw [Category.assoc, hGs, hFs])
      (NMarked.pt 0) = fibreMap F hFs (NMarked.pt 0) ≫ fibreMap G hGs (NMarked.pt 0) := by
    refine (cancel_mono (fibre sE (NMarked.pt 0)).ι).1 ((Subcomplex.lift_ι _ _).trans ?_)
    refine ((Category.assoc _ _ _).trans ?_).symm
    rw [fibreMap, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc]
  rw [h]
  exact PresentableObj.preservesSmallColimits_comp hFf hGf

/-- **A left adjoint over the marked sets and the algebra keeping coCartesian edges is a
colimit-preserving linear functor.** -/
theorem Adjunction.IsOver.isCocontinuousModuleFunctor {C D : SSet.QCat.{u}}
    {sC : C.obj ⟶ NMarked.{u} Unit} {rC : C.obj ⟶ V} {sD : D.obj ⟶ NMarked.{u} Unit}
    {rD : D.obj ⟶ V} [InnerFibration sC] [InnerFibration sD] {F : C ⟶ D} {G : D ⟶ C}
    {adj : InfinityCat.Adjunction F G} (h : adj.IsOver (lift sC rC) (lift sD rD))
    (hc : ∀ e : C.obj _⦋1⦌, IsCoCartesianEdge sC e → IsCoCartesianEdge sD (F.hom.app _ e)) :
    IsCocontinuousModuleFunctor.{w} sC rC sD rD F.hom := by
  have hs : adj.IsOver sC sD := by
    simpa only [lift_fst] using h.comp_base (fst (NMarked.{u} Unit) V)
  have hr : adj.IsOver rC rD := by
    simpa only [lift_snd] using h.comp_base (snd (NMarked.{u} Unit) V)
  exact ⟨hr.1, hs.1, hc, hs.preservesSmallColimits_fibreMap _⟩

end InfinityCat

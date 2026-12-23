import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction

/-!
# Restriction along a bilinear functor of modules

A bilinear functor that preserves colimits in each variable, followed by a colimit-preserving
linear functor, is again one.  So restriction along a bilinear functor `P` carries linear
functors out of its target to bilinear functors, and `P` exhibits a tensor product as soon as
this restriction is an equivalence.

## Main results

* `InfinityCat.modulePairs.IsBilinearFunctor.comp`: composition with a linear functor.
* `InfinityCat.bilinearRestriction`: restriction along `P`.
* `InfinityCat.isUniversalBilinear_iff`: the criterion for a tensor product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {V N M T E : SSet.{u}} {q : V ⟶ NFin.{u}}
  {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}
  {P : modulePairs sN rN sM rM ⟶ T}

/-- A bilinear functor followed by a colimit-preserving linear functor is bilinear. -/
theorem modulePairs.IsBilinearFunctor.comp
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) {G : T ⟶ E}
    (hG : IsCocontinuousModuleFunctor.{w} sT rT sE rE G) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE (P ≫ G) := by
  obtain ⟨hPr, hPs, hPc, H, hH, hHP⟩ := modulePairs.isBilinearFunctor_iff.1 hP
  obtain ⟨hGr, hGs, hGc, hGf⟩ := hG
  refine modulePairs.isBilinearFunctor_iff.2
    ⟨by rw [Category.assoc, hGr, hPr], by rw [Category.assoc, hGs, hPs],
    fun e he => hGc _ (hPc e he), H ≫ fibreMap G hGs (NMarked.pt 0), hH.comp hGf, ?_⟩
  exact hHP.comp_right (fibreMap G hGs (NMarked.pt 0))

/-- Restriction along a bilinear functor carries linear functors to bilinear ones. -/
theorem range_pre_le_bilinearFunctors (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) :
    Subcomplex.range ((cocontinuousModuleFunctors.{w} sT rT sE rE).ι ≫
        (MonoidalClosed.pre P).app E) ≤ modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE := by
  refine le_inf ?_ (range_le_fullSubcomplex _ fun x => ?_)
  · refine range_le_fibre _ _ _ ?_
    rw [Category.assoc, ← (MonoidalClosed.pre P).naturality (lift sE rE), ← Category.assoc]
    have h : (cocontinuousModuleFunctors.{w} sT rT sE rE).ι ≫ (ihom T).map (lift sE rE) =
        SSet.const (homVertexEquiv T _ (lift sT rT)) := by
      exact (congrArg (Subcomplex.homOfLE (inf_le_left :
          cocontinuousModuleFunctors.{w} sT rT sE rE ≤ fibre ((ihom T).map (lift sE rE))
            (homVertexEquiv T _ (lift sT rT))) ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
    rw [h, const_comp, ← hP.1, ← hP.2.choose]
    refine congrArg SSet.const ?_
    exact congrArg (fun f => homVertexEquiv (modulePairs sN rN sM rM) _ f) (comp_lift P sT rT)
  · obtain ⟨hx₁, hx₂⟩ := x.2
    have hx : IsCocontinuousModuleFunctor.{w} sT rT sE rE ((homVertexEquiv T E).symm x.1) :=
      (vertex_mem_fullSubcomplex_iff x.1).1 hx₂
    change modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE _
    convert hP.comp hx
    rw [Equiv.symm_apply_eq]
    exact congrArg (((MonoidalClosed.pre P).app E).app _)
      ((homVertexEquiv T E).apply_symm_apply x.1).symm

/-- Restriction along a bilinear functor `P`, from the linear functors out of its target to the
bilinear functors. -/
noncomputable def bilinearRestriction (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) :
    (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) ⟶
      modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE :=
  Subcomplex.lift _ (range_pre_le_bilinearFunctors hP)

/-- The restriction along `P` is precomposition with `P`. -/
theorem bilinearRestriction_ι (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) :
    bilinearRestriction hP ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι =
      (cocontinuousModuleFunctors.{w} sT rT sE rE).ι ≫ (MonoidalClosed.pre P).app E :=
  rfl

/-- A bilinear functor `P` of presentable modules is *universal* if for every presentable module `E`
precomposition with `P` is an equivalence from the infinity-category of colimit-preserving linear
functors `T ⟶ E` to that of bilinear functors on `N × M` that preserve small colimits in each
variable. -/
def IsUniversalBilinear (q : V ⟶ NFin.{u}) (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
    (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V) (sT : T ⟶ NMarked.{u} Unit) (rT : T ⟶ V)
    (P : modulePairs sN rN sM rM ⟶ T) : Prop :=
  IsPresentableCommutativeModule.{w} q sN rN ∧ IsPresentableCommutativeModule.{w} q sM rM ∧
    IsPresentableCommutativeModule.{w} q sT rT ∧
      modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P ∧
    ∀ (E : SSet.{u}) (sE : E ⟶ NMarked.{u} Unit) (rE : E ⟶ V),
      IsPresentableCommutativeModule.{w} q sE rE →
        ∃ R : (cocontinuousModuleFunctors.{w} sT rT sE rE : SSet.{u}) ⟶
            modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE,
          R ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι =
              (cocontinuousModuleFunctors.{w} sT rT sE rE).ι ≫ (MonoidalClosed.pre P).app E ∧
            IsEquivalence R

/-- A bilinear functor of presentable modules is universal exactly when restriction along it is an
equivalence for every presentable test module. -/
theorem isUniversalBilinear_iff (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) :
    IsUniversalBilinear.{w} q sN rN sM rM sT rT P ↔
      IsPresentableCommutativeModule.{w} q sN rN ∧ IsPresentableCommutativeModule.{w} q sM rM ∧
        IsPresentableCommutativeModule.{w} q sT rT ∧
          ∀ (E : SSet.{u}) (sE : E ⟶ NMarked.{u} Unit) (rE : E ⟶ V),
            IsPresentableCommutativeModule.{w} q sE rE →
              IsEquivalence (bilinearRestriction (sE := sE) (rE := rE) hP) := by
  refine ⟨fun ⟨hN, hM, hT, _, h⟩ => ⟨hN, hM, hT, fun E sE rE hE => ?_⟩,
    fun ⟨hN, hM, hT, h⟩ => ⟨hN, hM, hT, hP, fun E sE rE hE => ⟨_, rfl, h E sE rE hE⟩⟩⟩
  obtain ⟨R, hR, hR'⟩ := h E sE rE hE
  obtain rfl : R = bilinearRestriction hP :=
    (cancel_mono (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι).1
      (hR.trans (bilinearRestriction_ι hP).symm)
  exact hR'

end InfinityCat

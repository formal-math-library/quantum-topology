import Canon.Lemmas.FurtherTheory.ProductTensor.BarMap
import Canon.Lemmas.InfinityCat.Multilinear.Basic

/-!
# Isomorphic right modules have the same relative tensor products

## Main results

* `FurtherTheory.isStableRelativeTensor_moduleBarMap_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M M' N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A} {l : N ⟶ A}

/-- An isomorphism over `A` is linear. -/
theorem isLinearFunctor_of_iso (e : M' ≅ M) (he : e.hom ≫ r = r') :
    IsLinearFunctor p r' r e.hom := by
  refine ⟨he, fun x hx => IsCoCartesianEdge.of_isPullback (t := e.inv) (p := r' ≫ p) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨?_⟩) ?_⟩
  · rw [← he, Category.assoc, e.inv_hom_id_assoc, Category.comp_id]
  · rw [← NatTrans.comp_app_apply, e.hom_inv_id]
    exact hx

/-- An isomorphism over `A` preserves colimits. -/
theorem preservesSmallColimits_underlying_of_iso (e : M' ≅ M) (he : e.hom ≫ r = r') :
    SSet.PreservesSmallColimits.{w} (isLinearFunctor_of_iso (p := p) e he).underlying := by
  have he' : e.inv ≫ r' = r := by rw [← he, e.inv_hom_id_assoc]
  have : IsIso (isLinearFunctor_of_iso (p := p) e he).underlying :=
    ⟨(isLinearFunctor_of_iso (p := p) e.symm he').underlying,
      (cancel_mono (tensoredUnderlying p r').ι).1
        (congrArg ((tensoredUnderlying p r').ι ≫ ·) e.hom_inv_id),
      (cancel_mono (tensoredUnderlying p r).ι).1
        (congrArg ((tensoredUnderlying p r).ι ≫ ·) e.inv_hom_id)⟩
  exact fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

/-- **Isomorphic right modules have the same relative tensor products.** -/
theorem isStableRelativeTensor_moduleBarMap_comp (hr : IsCoCartesianFibration (r ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl : IsLeftTensored p l) (e : M' ≅ M) (he : e.hom ≫ r = r') {P : pullback r l ⟶ T}
    (hP : IsStableRelativeTensor.{w} p r l P) :
    IsStableRelativeTensor.{w} p r' l (moduleBarMap l he ≫ P) := by
  have he' : e.inv ≫ r' = r := by rw [← he, e.inv_hom_id_assoc]
  have hr' : IsCoCartesianFibration (r' ≫ p) := hr.of_isPullback (t := e.hom) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by rw [← he, Category.assoc, Category.comp_id, Category.assoc]⟩)
  have hrc' : ∀ x, IsCoCartesianEdge (r' ≫ p) x → IsCoCartesianEdge p (r'.app _ x) := fun x hx => by
    rw [← he, NatTrans.comp_app_apply]
    exact hrc _ ((isLinearFunctor_of_iso e he).2 x hx)
  have h : ∀ {E : SSet.{u}} (G : pullback r l ⟶ E),
      IsBalancedCocontinuous.{w} p r' l (moduleBarMap l he ≫ G) ↔
        IsBalancedCocontinuous.{w} p r l G :=
    fun G => ⟨fun hG => by
      have := isBalancedCocontinuous_moduleBarMap_comp hr hrc hl (isLinearFunctor_of_iso e.symm he')
        (preservesSmallColimits_underlying_of_iso e.symm he') hG
      rwa [← Category.assoc, moduleBarMap_comp_eq_id _ _ e.inv_hom_id, Category.id_comp] at this,
    isBalancedCocontinuous_moduleBarMap_comp hr' hrc' hl (isLinearFunctor_of_iso e he)
      (preservesSmallColimits_underlying_of_iso e he)⟩
  have : IsIso (moduleBarMap l he) :=
    ⟨moduleBarMap l he', moduleBarMap_comp_eq_id _ _ e.hom_inv_id,
      moduleBarMap_comp_eq_id _ _ e.inv_hom_id⟩
  refine ⟨hP.1, hP.2.1, (h _).2 hP.2.2.1, fun E _ hE hEs => ?_⟩
  refine RestrictsToEquivalence.comp (hP.2.2.2 E ‹_› hE hEs)
    (restrictsToEquivalence_of_isIso _ fun v => ?_)
  change IsBalancedCocontinuous.{w} p r' l
    (homOfVertex (((MonoidalClosed.pre (moduleBarMap l he)).app E).app (op ⦋0⦌) v)) ↔
      IsBalancedCocontinuous.{w} p r l (homOfVertex v)
  rw [homOfVertex_pre]
  exact h _

end FurtherTheory

import Canon.DerivedGeometry.IntegralTransforms
import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.Quasicategory.ShapeIso

/-!
# Integral transforms along isomorphisms

Values of a right adjoint, and so integral transforms, do not change along an isomorphism of the
infinity-category in which they lie.

## Main results

* `FurtherTheorems.PerfectStacks.isRightAdjointValue_iff_of_isIso`
* `FurtherTheorems.PerfectStacks.isIntegralTransform_iff_of_isIso`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite InfinityCat

namespace FurtherTheorems.PerfectStacks

/-- An isomorphism over a base gives isomorphisms of the fibres. -/
theorem isIso_fibreMap_of_isIso {M N B : SSet.{u}} {f : M ⟶ N} [IsIso f] {q : N ⟶ B} {q' : M ⟶ B}
    (h : f ≫ q = q') (b : B _⦋0⦌) : IsIso (fibreMap f h b) := by
  have h' : inv f ≫ q' = q := by rw [← h, IsIso.inv_hom_id_assoc]
  have e₁ : fibreMap f h b ≫ (fibre q b).ι = (fibre q' b).ι ≫ f := Subcomplex.lift_ι _ _
  have e₂ : fibreMap (inv f) h' b ≫ (fibre q' b).ι = (fibre q b).ι ≫ inv f := Subcomplex.lift_ι _ _
  refine ⟨fibreMap (inv f) h' b, (cancel_mono (fibre q' b).ι).1 ?_,
    (cancel_mono (fibre q b).ι).1 ?_⟩
  · rw [Category.assoc, e₂, reassoc_of% e₁, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, e₁, reassoc_of% e₂, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- An isomorphism of simplicial sets is a bijection on simplices. -/
theorem bijective_app_of_isIso {M N : SSet.{u}} (f : M ⟶ N) [IsIso f] (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (f.app d) :=
  (isIso_iff_bijective (f.app d)).1 inferInstance

variable {A B C C' E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {g : A ⟶ C} {g' : A ⟶ C'} {hB : B ⟶ E} {hC : C ⟶ E} {hC' : C' ⟶ E} {h : hC ≫ qE = qC}
  {h' : hC' ≫ qE = qC'} {w : C' ⟶ C} [IsIso w]

/-- Values of a right adjoint do not change along an isomorphism. -/
theorem isRightAdjointValue_iff_of_isIso (hw : w ≫ hC = hC') {c : C' _⦋0⦌} {e : E _⦋1⦌} :
    IsRightAdjointValue hC h (w.app _ c) e ↔ IsRightAdjointValue hC' h' c e := by
  have hq : w ≫ qC = qC' := by rw [← h, reassoc_of% hw, h']
  have := isIso_fibreMap_of_isIso hq (NDelta.corolla 1)
  have hm : fibreMap hC' h' (NDelta.corolla 1) =
      fibreMap w hq (NDelta.corolla 1) ≫ fibreMap hC h (NDelta.corolla 1) := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, fibreMap, fibreMap, fibreMap,
      Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, hw]
  refine exists_congr fun y => ?_
  let i := pullback.map
    (altSliceOver.forget (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})))
    (fibreMap hC' h' (NDelta.corolla 1)) (altSliceOver.forget (SSet.const y))
    (fibreMap hC h (NDelta.corolla 1)) (𝟙 _) (fibreMap w hq (NDelta.corolla 1)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans hm)
  have h₁ : i ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have h₂ : i ≫ pullback.snd _ _ = pullback.snd _ _ ≫ fibreMap w hq (NDelta.corolla 1) :=
    pullback.lift_snd _ _ _
  refine (bijective_app_of_isIso i (op ⦋0⦌)).surjective.exists.trans (exists_congr fun z =>
    and_congr (isHomTerminal_iff_of_iso (asIso i) z) (and_congr ?_ (iff_of_eq ?_)))
  · refine Iff.trans (iff_of_eq ?_) (bijective_app_of_isIso w (op ⦋0⦌)).injective.eq_iff
    rw [← NatTrans.comp_app_apply, h₂]
    rfl
  · rw [← NatTrans.comp_app_apply, h₁]

/-- **Integral transforms along an isomorphism.**  For an isomorphism `w : C' ⟶ C` under `A`, a
family of linear functors to `C'` is the integral transform exactly if the family followed by `w`
is the one with values in `C`. -/
theorem isIntegralTransform_iff_of_isIso (hw : w ≫ hC = hC') (hg : g' ≫ w = g) {T}
    (hT : IsInducedModuleMap qC' qC g' g w T) {Φ Φ'}
    (hΦ : Φ ≫ Subcomplex.ι _ = Φ' ≫ Subcomplex.ι _ ≫ (ihom _).map T)
    (hm : IsMonoidalFunctor p qC g ∧ IsMonoidalFunctor qC qE hC ↔
      IsMonoidalFunctor p qC' g' ∧ IsMonoidalFunctor qC' qE hC') :
    IsIntegralTransform.{w} p qB f g hB hC h Φ ↔
      IsIntegralTransform.{w} p qB f g' hB hC' h' Φ' := by
  have hu : MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) =
      MonoidalClosed.uncurry (Φ' ≫ Subcomplex.ι _) ≫ T := by
    rw [hΦ, ← Category.assoc, MonoidalClosed.uncurry_natural_right]
  have hv : MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ leftModuleOfFunctor.arrow qC g ≫
      (ihom (Δ[1] : SSet.{u})).map hC = MonoidalClosed.uncurry (Φ' ≫ Subcomplex.ι _) ≫
        leftModuleOfFunctor.arrow qC' g' ≫ (ihom (Δ[1] : SSet.{u})).map hC' := by
    rw [hu, Category.assoc, reassoc_of% hT.2, ← Functor.map_comp, hw]
  have ht : T ≫ leftModuleOfFunctor.source qC g = leftModuleOfFunctor.source qC' g' ≫ w := by
    have := congrArg (· ≫ arrowEnd _ 0) hT.2
    simp only [Category.assoc, map_arrowEnd] at this
    exact this
  have hs : ∀ m, (leftModuleOfFunctor.source qC g).app (op ⦋0⦌)
      ((MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app _ m) =
        w.app _ ((leftModuleOfFunctor.source qC' g').app _
          ((MonoidalClosed.uncurry (Φ' ≫ Subcomplex.ι _)).app _ m)) := fun m => by
    rw [hu]
    exact congrArg (fun φ => φ.app (op ⦋0⦌)
      ((MonoidalClosed.uncurry (Φ' ≫ Subcomplex.ι _)).app _ m)) ht
  have hc : f ≫ hB = g ≫ hC ↔ f ≫ hB = g' ≫ hC' := by rw [← hg, Category.assoc, hw]
  unfold IsIntegralTransform
  rw [hv, hc]
  simp only [hs, isRightAdjointValue_iff_of_isIso (h' := h') hw]
  tauto

end FurtherTheorems.PerfectStacks

import Canon.Bridge.Proofs.HigherCat.Tower.Cocone

/-!
# Comparison of limits along a span of diagrams

If a diagram of Kan complexes maps by levelwise weak equivalences to two injectively fibrant
diagrams and a cone over it maps by a weak equivalence to the limit of one of them, then it maps
by a weak equivalence to the limit of the other: both limits are the maps out of the point into
an injectively fibrant replacement of the diagram.

## Main results

* `InfinityCat.isWeakEquivalence_limit_of_span`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {J : Type} [SmallCategory J] {Y' Y : J ⥤ SSet.{u}}

/-- An extension to the replacement of a levelwise weak equivalence carries the maps out of the
point by a weak equivalence. -/
theorem exists_replacement_map (g : Y' ⟶ Y) (hY' : ∀ j, SSet.KanComplex (Y'.obj j))
    (hY : Canon.IsInjectivelyFibrant Y) (hg : ∀ j, HigherCat.IsWeakEquivalence (g.app j)) :
    ∃ v : Canon.InjectiveReplacement.obj Y' ⟶ Y,
      Canon.InjectiveReplacement.unit Y' ≫ v = g ∧
        HigherCat.IsWeakEquivalence (Canon.mapSpace.postcomp (𝟙_ (J ⥤ SSet.{u})) v) := by
  have hη := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y'
  obtain ⟨v, hv⟩ := hY (Canon.InjectiveReplacement.unit Y')
    (Canon.InjectiveReplacement.mono_unit Y') hη g
  refine ⟨v, hv, (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise (fun j => ?_)
      (Canon.InjectiveReplacement.isInjectivelyFibrant hY') hY _)⟩
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hη j)).of_comp_left ?_)
  rw [← NatTrans.comp_app, hv]
  exact hg j

/-- **Comparison of limits along a span.** If a cone over a diagram of Kan complexes maps by a
weak equivalence to the limit of one of two injectively fibrant diagrams levelwise equivalent to
it, it maps by one to the limit of the other. -/
theorem isWeakEquivalence_limit_of_span {T : J ⥤ SSet.{u}} (g : Y' ⟶ Y) (h : Y' ⟶ T)
    (hY' : ∀ j, SSet.KanComplex (Y'.obj j)) (hY : Canon.IsInjectivelyFibrant Y)
    (hT : Canon.IsInjectivelyFibrant T) (hg : ∀ j, HigherCat.IsWeakEquivalence (g.app j))
    (hh : ∀ j, HigherCat.IsWeakEquivalence (h.app j)) (s : Cone Y') {c : Cone Y} (hc : IsLimit c)
    {c' : Cone T} (hc' : IsLimit c') (β : s.pt ⟶ c.pt)
    (hβ : ∀ j, β ≫ c.π.app j = s.π.app j ≫ g.app j) (hβw : HigherCat.IsWeakEquivalence β)
    (γ : s.pt ⟶ c'.pt) (hγ : ∀ j, γ ≫ c'.π.app j = s.π.app j ≫ h.app j) :
    HigherCat.IsWeakEquivalence γ := by
  obtain ⟨v, hv, hvw⟩ := exists_replacement_map g hY' hY hg
  obtain ⟨w, hw, hww⟩ := exists_replacement_map h hY' hT hh
  have := Canon.mapSpace.isIso_coneMap hc
  have := Canon.mapSpace.isIso_coneMap hc'
  let η := Canon.InjectiveReplacement.unit Y'
  let e := Canon.mapSpace.coneMap s ≫ Canon.mapSpace.postcomp _ η
  have key : ∀ {Z : J ⥤ SSet.{u}} (d : Cone Z) (u : Canon.InjectiveReplacement.obj Y' ⟶ Z)
      (f : Y' ⟶ Z) (δ : s.pt ⟶ d.pt), η ≫ u = f →
      (∀ j, δ ≫ d.π.app j = s.π.app j ≫ f.app j) →
      δ ≫ Canon.mapSpace.coneMap d = e ≫ Canon.mapSpace.postcomp _ u := by
    intro Z d u f δ hu hδ
    rw [Canon.mapSpace.comp_coneMap (c := (Cone.postcompose f).obj s) (c' := d) δ hδ,
      ← Canon.mapSpace.coneMap_postcomp, ← hu, Canon.mapSpace.postcomp_comp, ← Category.assoc]
  have he : HigherCat.IsWeakEquivalence e := by
    refine HigherCat.IsWeakEquivalence.of_comp_right hvw ?_
    rw [← key c v g β hv hβ]
    exact hβw.comp (HigherCat.isWeakEquivalence_of_isIso _)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (Canon.mapSpace.coneMap c')) ?_
  rw [key c' w h γ hw hγ]
  exact he.comp hww

end InfinityCat

end

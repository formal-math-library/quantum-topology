import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MarkedFinSet
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.InfinityCat.ConstantSections

/-!
# The constant families of true propositions over finite sets with a marked point

Over the finite sets with a marked point the families of propositions with disjunction have the
section of the constant families at truth.  Its functor over the empty set is an isomorphism of
points, and it moves the coCartesian edge of the inclusion of no point into one: the disjunction
of no propositions is false.

## Main results

* `InfinityCat.TruthSection.map`: the section.
* `InfinityCat.TruthSection.preservesSmallColimits`,
  `InfinityCat.TruthSection.exists_not_isCoCartesianEdge`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.TruthSection

/-- Two families with no members are equal. -/
theorem eq_of_card_eq_zero {L : Type} {X Y : JoinFam L} (hX : X.card = 0)
    (hY : Y.card = 0) : X = Y := by
  obtain ⟨m, x⟩ := X
  obtain ⟨n, y⟩ := Y
  subst hX hY
  exact congrArg _ (funext fun i => i.elim0)

/-- The constant families at truth, over the sets with a marked point. -/
noncomputable abbrev families : NMarked.{0} Unit ⟶ nerve (JoinFam Prop) :=
  nerveMap (MarkedFin.collapse.{0} (ι := Unit) ⋙ JoinFam.constSection True)

/-- The section that they give of the families of truth values, with join, over the sets with a
marked point. -/
noncomputable abbrev map :
    NMarked.{0} Unit ⟶ pullback (JoinFam.proj Prop) (NMarked.collapse (ι := Unit)) :=
  pullback.lift families (𝟙 _) rfl

/-- The functor of underlying infinity-categories of that section is an isomorphism of
points. -/
theorem isIso_fibreMap
    (hs : map ≫ pullback.snd (JoinFam.proj Prop) (NMarked.collapse (ι := Unit)) = 𝟙 _) :
    IsIso (fibreMap map hs (NMarked.pt.{0} (ι := Unit) 0)) := by
  have hfib : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (fibre (pullback.snd (JoinFam.proj Prop)
      NMarked.collapse) (NMarked.pt.{0} (ι := Unit) 0) : SSet.{0}).obj Δ),
      map.app Δ ((pullback.snd (JoinFam.proj Prop) NMarked.collapse).app Δ z.1) = z.1 := by
    intro Δ z
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ d => ?_
    let b := (pullback.snd (JoinFam.proj Prop) NMarked.collapse).app (op ⦋d⦌) z.1
    have hb : ∀ i : Fin (d + 1), (b.obj i).card = 0 := fun i => by
      obtain ⟨φ, hφ⟩ := z.2
      exact (congrArg (fun σ : ComposableArrows (MarkedFin.{0} Unit) d => (σ.obj i).card)
        hφ.symm).trans rfl
    have h₁ : (pullback.fst (JoinFam.proj Prop) NMarked.collapse).app _ (map.app _ b) =
        families.app _ b := congrArg (fun φ => φ.app (op ⦋d⦌) b) (pullback.lift_fst families _ _)
    refine app_ext_of_isPullback (IsPullback.of_hasPullback (JoinFam.proj Prop) NMarked.collapse)
      (h₁.trans ?_) (congrArg (fun φ => φ.app (op ⦋d⦌) b) hs)
    let a : ComposableArrows (JoinFam Prop) d :=
      (pullback.fst (JoinFam.proj Prop) NMarked.collapse).app (op ⦋d⦌) z.1
    have ha : a ⋙ JoinFam.index Prop = b ⋙ MarkedFin.collapse :=
      congrArg (fun φ : pullback (JoinFam.proj Prop) NMarked.collapse ⟶ NFin.{0} =>
        φ.app (op ⦋d⦌) z.1) pullback.condition
    have hobj : ∀ i : Fin (d + 1),
        (b ⋙ MarkedFin.collapse ⋙ JoinFam.constSection True).obj i = a.obj i := fun i => by
      have hc : (a.obj i).card = 0 :=
        (congrArg (fun σ : ComposableArrows FinPtd.{0} d => (σ.obj i).card) ha).trans (hb i)
      exact eq_of_card_eq_zero (hb i) hc
    show (b ⋙ MarkedFin.collapse ⋙ JoinFam.constSection True) = a
    refine CategoryTheory.Functor.ext hobj fun i j f => (JoinFam.index Prop).map_injective ?_
    have hm := Functor.congr_hom ha.symm f
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
      eqToHom_map]
    exact hm
  refine ⟨fibreMap (pullback.snd _ _) (Category.comp_id _) _, ?_, ?_⟩
  · rw [← cancel_mono (fibre (𝟙 _) (NMarked.pt.{0} (ι := Unit) 0)).ι]
    simp [fibreMap, hs]
  · rw [← cancel_mono (fibre (pullback.snd (JoinFam.proj Prop) NMarked.collapse)
      (NMarked.pt.{0} (ι := Unit) 0)).ι]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine Eq.trans ?_ (hfib Δ z)
    simp [fibreMap]

/-- The functor of underlying infinity-categories of that section preserves colimits. -/
theorem preservesSmallColimits
    (hs : map ≫ pullback.snd (JoinFam.proj Prop) (NMarked.collapse (ι := Unit)) = 𝟙 _) :
    SSet.PreservesSmallColimits.{w} (fibreMap map hs (NMarked.pt.{0} (ι := Unit) 0)) := by
  have := isIso_fibreMap hs
  exact fun K _ p k hk => mapsToColimit_of_isIso _ hk

/-- The section moves a coCartesian edge, that of the inclusion of no point into one. -/
theorem exists_not_isCoCartesianEdge :
    ∃ e : (NMarked.{0} Unit) _⦋1⦌, e = ComposableArrows.mk₁
        (fun i => i.elim0 : MarkedFin.of.{0} (ι := Unit) 0 ⟶ MarkedFin.of 1) ∧
      ¬ IsCoCartesianEdge (pullback.snd (JoinFam.proj Prop) NMarked.collapse)
        (map.app _ e) := by
  refine ⟨_, rfl, fun hco => ?_⟩
  have h := isCoCartesianEdge_app_of_isPullback (JoinFam.index Prop)
    (IsPullback.of_hasPullback (JoinFam.proj Prop) NMarked.collapse)
    JoinFam.isCoCartesianFibration_proj hco
  have h' : (pullback.fst (JoinFam.proj Prop) NMarked.collapse).app (op ⦋1⦌) (map.app _
        (ComposableArrows.mk₁ (fun i => i.elim0 : MarkedFin.of.{0} (ι := Unit) 0 ⟶ MarkedFin.of 1))) =
      ComposableArrows.mk₁ ((JoinFam.constSection True).map
        (MarkedFin.collapse.map (fun i => i.elim0 :
          MarkedFin.of.{0} (ι := Unit) 0 ⟶ MarkedFin.of 1))) :=
    (congrArg (fun φ : NMarked.{0} Unit ⟶ nerve (JoinFam Prop) => φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (fun i => i.elim0 : MarkedFin.of.{0} (ι := Unit) 0 ⟶ MarkedFin.of 1)))
      (pullback.lift_fst families (𝟙 _) _)).trans (nerveMap_app_mk₁ _ _)
  exact (eq_iff_iff.1 (JoinFam.eq_bot_of_isCoCartesianEdge_constSection True _ (0 : Fin 1)
    (h' ▸ h))).1 trivial

/-- Maps into the fibre of the identity over a vertex are equal. -/
theorem hom_ext_fibre_id {B K : SSet.{u}} (b : B _⦋0⦌)
    (f g : K ⟶ (fibre (𝟙 B) b : SSet.{u})) : f = g := by
  rw [← cancel_mono (fibre (𝟙 B) b).ι]
  have h : (fibre (𝟙 B) b).ι = SSet.const b := by
    simpa using fibre_ι_comp (𝟙 B) b
  rw [h, comp_const, comp_const]

end InfinityCat.TruthSection

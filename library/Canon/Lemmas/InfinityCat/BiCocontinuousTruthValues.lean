import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.OrderBifunctors
import Canon.Lemmas.SSet.CoconeSpaceMap

/-!
# Functors of two variables on the truth values

Conjunction on the nerve of the truth values preserves least upper bounds in each variable and
does not preserve them jointly, while a projection preserves them in one variable only.

## Main results

* `InfinityCat.TruthPair.preservesColimitsInEachVariable_andMap`: conjunction preserves colimits
  in each variable.
* `InfinityCat.TruthPair.not_preservesSmallColimits_andMap`: it does not preserve them jointly.
* `InfinityCat.TruthPair.not_preservesSmallColimits_const_true`: the constant functor at truth
  does not preserve colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.TruthPair

/-- Conjunction, as a functor of two variables on the nerve of the truth values. -/
def andMap : nerve Prop ⊗ nerve Prop ⟶ nerve Prop :=
  pairNerve (f := fun a b : Prop => a ⊓ b) fun _ _ h => inf_le_inf h.1 h.2

/-- Conjunction preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_andMap :
    PreservesColimitsInEachVariable.{w} andMap :=
  preservesColimitsInEachVariable_pairNerve _
    (fun q _ _ h =>
      GaloisConnection.isLUB_l_image (l := fun a : Prop => a ⊓ q) (u := fun c => q ⇨ c)
        (fun _ _ => le_himp_iff.symm) h)
    fun p _ _ h =>
      GaloisConnection.isLUB_l_image (l := fun a : Prop => p ⊓ a) (u := fun c => p ⇨ c)
        (fun _ _ => le_himp_iff'.symm) h

/-- Conjunction does not preserve small colimits as a functor out of the product: the join of
`(true, false)` and `(false, true)` is `(true, true)`. -/
theorem not_preservesSmallColimits_andMap : ¬ SSet.PreservesSmallColimits.{w} andMap := by
  intro h
  let x : Bool → OrderPair Prop := fun b => if b then ⟨True, False⟩ else ⟨False, True⟩
  let p : DiscreteDiagram.sset Bool ⟶ nerve (OrderPair Prop) :=
    DiscreteDiagram.hom fun b => nerveEquiv.symm (x b)
  have hp : ∀ b, nerveEquiv (p.app (op ⦋0⦌) b) = x b := fun b =>
    (congrArg nerveEquiv (DiscreteDiagram.hom_app_zero (C := nerve (OrderPair Prop))
      (fun b => nerveEquiv.symm (x b)) b)).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (⟨True, True⟩ : OrderPair Prop)
    fun _ => ⟨fun _ => trivial, fun _ => trivial⟩
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hc]
    exact ⟨fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun b hb =>
      ⟨fun _ => ((hp true).symm.trans_le (hb ⟨true, rfl⟩)).1 trivial,
        fun _ => ((hp false).symm.trans_le (hb ⟨false, rfl⟩)).2 trivial⟩⟩
  have hl := (mapsToColimit_nerve_iff_isLUB ((nerveProdOrderIso Prop).inv ≫ andMap) p c).1
    (MapsToColimit.comp (mapsToColimit_of_isIso _ hcol)
      fun c' hc' => h _ (fun _ => inferInstanceAs (Small.{w} Bool)) _ c' hc')
  have hval : ∀ z : (nerve (OrderPair Prop)) _⦋0⦌,
      nerveEquiv (((nerveProdOrderIso Prop).inv ≫ andMap).app (op ⦋0⦌) z) =
        ((nerveEquiv z).fst ⊓ (nerveEquiv z).snd) := fun _ => rfl
  rw [hval, hc] at hl
  refine hl.2 (show False ∈ upperBounds _ from ?_) ⟨trivial, trivial⟩
  rintro _ ⟨b, rfl⟩
  refine le_of_eq_of_le (hval (p.app (op ⦋0⦌) b)) ?_
  rw [hp]
  cases (show Bool from b)
  · exact fun hx => hx.1
  · exact fun hx => hx.2

/-- The constant functor at truth does not preserve the colimit of the empty diagram. -/
theorem not_preservesSmallColimits_const_true :
    ¬ SSet.PreservesSmallColimits.{w}
      (SSet.const (nerveEquiv.symm True) : nerve Prop ⟶ nerve Prop) := by
  intro h
  let p : DiscreteDiagram.sset PEmpty.{1} ⟶ nerve Prop := DiscreteDiagram.hom PEmpty.elim
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p False fun k => PEmpty.elim k
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hc]
    exact ⟨fun _ ⟨k, _⟩ => PEmpty.elim k, fun _ _ => False.elim⟩
  have hl := (mapsToColimit_nerve_iff_isLUB _ p c).1
    (h _ (fun _ => inferInstanceAs (Small.{w} PEmpty.{1})) p c hcol)
  exact ((congrArg nerveEquiv (const_app_vertex (K := nerve Prop) (X := nerve Prop) _ _)).trans
    (Equiv.apply_symm_apply _ True)).symm.trans_le
      (hl.2 (show False ∈ upperBounds _ from fun _ ⟨k, _⟩ => PEmpty.elim k)) trivial

/-- Identity maps preserve small colimits. -/
theorem preservesSmallColimits_id (X : SSet.{u}) : SSet.PreservesSmallColimits.{w} (𝟙 X) :=
  fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

end InfinityCat.TruthPair

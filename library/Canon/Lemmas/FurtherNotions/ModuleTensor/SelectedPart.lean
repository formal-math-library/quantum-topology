import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows
import Canon.Lemmas.FurtherNotions.ModuleTensor.Exchange
import Canon.Lemmas.SatakeTheory.NerveCartesian

/-!
# Finite sets with a selected part

A part of a finite set with marked points is given by the arrow to it that forgets the other points.
With one marked point, a set with a selected part can be pulled back along any map: the new part
consists of the points that go to the part or to the marked point.

## Main definitions

* `FurtherNotions.MarkedFin.Selected`: finite sets with a selected part.
* `FurtherNotions.NMarked.selections`: the arrows to the selected parts.

## Main results

* `FurtherNotions.MarkedFin.Selected.isCartesianEdge`
* `FurtherNotions.MarkedFin.Selected.exists_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

namespace MarkedFin

/-- A point that goes to the marked point after the exchange went to the base point. -/
theorem eq_base_of_exchange {X Y : InfinityCat.MarkedFin.{u} Unit} (f : X ⟶ Y) (i : Fin X.card)
    (h : exchange.map f i = MarkedPos.marked ()) : f i = MarkedPos.base := by
  change (MarkedPos.markBase (f i)).relabel InfinityCat.NMarked.keepFst = _ at h
  generalize f i = x at h ⊢
  rcases x with _ | ⟨⟩ | j
  · rfl
  · exact nomatch (h : MarkedPos.base = _)
  · exact nomatch (Option.some.inj h : (Sum.inr j : Unit ⊕ _) = Sum.inl ())

/-- An arrow of sets with marked points *selects* points if it forgets the others and is a
bijection on these. -/
def IsSelection (ι : Type) : ObjectProperty (Arrow (InfinityCat.MarkedFin.{u} ι)) := fun f =>
  (∀ j : Fin f.right.card, ∃! i : Fin f.left.card, f.hom i = MarkedPos.elem j) ∧
    ∀ i a, f.hom i ≠ MarkedPos.marked a

/-- The category of finite sets with marked points and a selected part. -/
abbrev Selected (ι : Type) : Type u :=
  (IsSelection.{u} ι).FullSubcategory

namespace Selected

/-- The functor to the whole set. -/
abbrev whole (ι : Type) : Selected.{u} ι ⥤ InfinityCat.MarkedFin.{u} ι :=
  (IsSelection.{u} ι).ι ⋙ Arrow.leftFunc

/-- The functor to the selected part. -/
abbrev part (ι : Type) : Selected.{u} ι ⥤ InfinityCat.MarkedFin.{u} ι :=
  (IsSelection.{u} ι).ι ⋙ Arrow.rightFunc

/-- The arrow from a set to its selected part, as a natural transformation. -/
def arrow (ι : Type) : whole.{u} ι ⟶ part ι :=
  Functor.whiskerLeft _ Arrow.leftToRight

variable {ι : Type} {X Y Z : Selected.{u} ι}

/-- The map of the selected parts on a selected point. -/
theorem right_apply (f : X ⟶ Y) {i : Fin X.obj.left.card} {j : Fin X.obj.right.card}
    (h : X.obj.hom i = MarkedPos.elem j) :
    f.hom.right j = (f.hom.left i).bind Y.obj.hom := by
  have hw : (f.hom.left ≫ Y.obj.hom) i = (X.obj.hom ≫ f.hom.right) i :=
    congrFun (Arrow.w f.hom) i
  refine Eq.trans ?_ hw.symm
  change _ = (X.obj.hom i).bind f.hom.right
  rw [h]
  rfl

/-- Maps of sets with a selected part are determined on the whole sets. -/
theorem hom_ext {f g : X ⟶ Y} (h : f.hom.left = g.hom.left) : f = g := by
  refine ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ h (funext fun j => ?_))
  obtain ⟨i, hi, -⟩ := X.property.1 j
  rw [right_apply f hi, right_apply g hi, h]

/-- A value is not the base point if a map that sends no ordinary point there does not send it
there. -/
theorem eq_base_of_bind {m n : ℕ} {x : MarkedPos ι m} {f : Fin m → MarkedPos ι n}
    (hf : ∀ i, f i ≠ MarkedPos.base) (h : x.bind f = MarkedPos.base) : x = MarkedPos.base := by
  rcases x with _ | a | i
  · rfl
  · exact nomatch h
  · exact absurd h (hf i)

/-- **Cartesian arrows of sets with a selected part**: no selected point is forgotten. -/
theorem existsUnique_lift (f : X ⟶ Y) (hf : ∀ j, f.hom.right j ≠ MarkedPos.base) (g : Z ⟶ Y)
    (w : Z.obj.left ⟶ X.obj.left) (h : w ≫ f.hom.left = g.hom.left) :
    ∃! k : Z ⟶ X, k.hom.left = w ∧ k ≫ f = g := by
  choose pre hpre hu using Z.property.1
  have hw : w ≫ X.obj.hom = Z.obj.hom ≫
      (fun j => (w (pre j)).bind X.obj.hom : Z.obj.right ⟶ X.obj.right) := funext fun i => by
    change (w i).bind X.obj.hom = (Z.obj.hom i).bind fun j => (w (pre j)).bind X.obj.hom
    rcases hi : Z.obj.hom i with _ | a | j
    · refine eq_base_of_bind hf ?_
      have e₁ : (w ≫ X.obj.hom) ≫ f.hom.right = Z.obj.hom ≫ g.hom.right := by
        rw [Category.assoc, ← Arrow.w f.hom, ← Arrow.w g.hom, ← Category.assoc, h]
      refine (congrFun e₁ i).trans ?_
      change (Z.obj.hom i).bind _ = _
      rw [hi]
      rfl
    · exact absurd hi (Z.property.2 i a)
    · rw [hu j i hi]
      rfl
  refine ⟨ObjectProperty.homMk (Arrow.homMk w _ hw), ⟨rfl, hom_ext h⟩, fun k hk => hom_ext hk.1⟩

/-- **Selected parts pull back.** -/
theorem exists_lift (Y : Selected.{u} ι) {S : InfinityCat.MarkedFin.{u} ι} (α : S ⟶ Y.obj.left) :
    ∃ (A : InfinityCat.MarkedFin.{u} ι) (a : S ⟶ A) (ha : IsSelection ι (Arrow.mk a))
      (f : (⟨Arrow.mk a, ha⟩ : Selected.{u} ι) ⟶ Y),
        f.hom.left = α ∧ ∀ j, f.hom.right j ≠ MarkedPos.base := by
  classical
  let P : Fin S.card → Prop := fun i => (α i).bind Y.obj.hom ≠ MarkedPos.base
  let e : {i // P i} ≃ Fin (Fintype.card {i // P i}) := Fintype.equivFin _
  let a : S ⟶ (InfinityCat.MarkedFin.of (Fintype.card {i // P i}) : InfinityCat.MarkedFin.{u} ι) :=
    fun i => if hi : P i then MarkedPos.elem (e ⟨i, hi⟩) else MarkedPos.base
  have hae : ∀ i j, a i = MarkedPos.elem j ↔ i = (e.symm j).1 := fun i j => by
    by_cases hi : P i
    · rw [show a i = MarkedPos.elem (e ⟨i, hi⟩) from dif_pos hi]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [← Sum.inr.inj (Option.some.inj h), Equiv.symm_apply_apply]
      · rw [show (⟨i, hi⟩ : {i // P i}) = e.symm j from Subtype.ext h, Equiv.apply_symm_apply]
    · rw [show a i = MarkedPos.base from dif_neg hi]
      refine ⟨nofun, fun h => absurd ?_ hi⟩
      rw [h]
      exact (e.symm j).2
  have ha : IsSelection ι (Arrow.mk a) :=
    ⟨fun j => ⟨(e.symm j).1, (hae _ j).2 rfl, fun i hi => (hae i j).1 hi⟩, fun i m hi => by
      change a i = _ at hi
      by_cases h : P i
      · rw [show a i = MarkedPos.elem (e ⟨i, h⟩) from dif_pos h] at hi
        exact nomatch (Option.some.inj hi : (Sum.inr _ : ι ⊕ _) = Sum.inl m)
      · rw [show a i = MarkedPos.base from dif_neg h] at hi
        exact nomatch hi⟩
  let b : (InfinityCat.MarkedFin.of (Fintype.card {i // P i}) : InfinityCat.MarkedFin.{u} ι) ⟶
      Y.obj.right := fun j => (α (e.symm j).1).bind Y.obj.hom
  have hb : α ≫ Y.obj.hom = a ≫ b := funext fun i => by
    change (α i).bind Y.obj.hom = (a i).bind b
    by_cases hi : P i
    · rw [show a i = MarkedPos.elem (e ⟨i, hi⟩) from dif_pos hi]
      exact congrArg (fun k : {i // P i} => (α k.1).bind Y.obj.hom)
        (e.symm_apply_apply ⟨i, hi⟩).symm
    · rw [show a i = MarkedPos.base from dif_neg hi]
      exact not_not.1 hi
  exact ⟨_, a, ha, ObjectProperty.homMk (Arrow.homMk α b hb), rfl, fun j => (e.symm j).2⟩

/-- The edge of a map that forgets no selected point is Cartesian over the sets. -/
theorem isCartesianEdge (f : X ⟶ Y) (hf : ∀ j, f.hom.right j ≠ MarkedPos.base) :
    SSet.IsCartesianEdge (nerveMap (whole.{u} ι)) (ComposableArrows.mk₁ f) :=
  (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ f).2 fun _ g w h => existsUnique_lift f hf g w h

end Selected

end MarkedFin

namespace NMarked

/-- The arrows that select points. -/
noncomputable def selections (ι : Type) :
    nerve (MarkedFin.Selected.{u} ι) ⟶ (ihom (Δ[1] : SSet.{u})).obj (InfinityCat.NMarked.{u} ι) :=
  transformationArrow (MarkedFin.Selected.arrow ι)

/-- The starts of the arrows are the whole sets. -/
theorem selections_start (ι : Type) :
    selections.{u} ι ≫ arrowEnd _ 0 = nerveMap (MarkedFin.Selected.whole ι) :=
  transformationArrow_arrowEnd_zero _

/-- The ends of the arrows are the selected parts. -/
theorem selections_finish (ι : Type) :
    selections.{u} ι ≫ arrowEnd _ 1 = nerveMap (MarkedFin.Selected.part ι) :=
  transformationArrow_arrowEnd_one _

end NMarked

end FurtherNotions

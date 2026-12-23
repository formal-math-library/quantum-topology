import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic
import Canon.Lemmas.InfinityCat.ModuleTensorUnique
import Canon.Lemmas.FurtherNotions.ModuleTensor.CutAround
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.Cofinal

/-!
# The steps of an interval with two marked points are cofinal

The steps of an interval and two further points form a set with two marked points, the first for the
steps after the image of a map of intervals and the second for those before it.  Up to the numbering
these are the downward-closed subsets of the vertices, so their functor is cofinal too.

## Main definitions and results

* `InfinityCat.TwoPointed.steps`: the functor.
* `InfinityCat.TwoPointed.isCofinal_nerveMap_steps`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open FurtherNotions FurtherNotions.MarkedFin FurtherNotions.CofinalInverting

namespace InfinityCat.TwoPointed

/-- Every step goes to a step or to a marked point. -/
theorem cutAround_map_ne_base {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y)
    (i : Fin (cutAround.obj X).card) : cutAround.map f i ≠ MarkedPos.base := by
  change (MarkedPos.markBase (MarkedFin.cut.map f i)).relabel NMarked.otherPoint ≠ MarkedPos.base
  rcases MarkedFin.cut.map f i with _ | _ | j <;> exact Option.some_ne_none _

/-- The steps of an interval and two marked points. -/
def steps : (DeltaN.{u} 1)ᵒᵖ ⥤ TwoPointed.{u} where
  obj X := MorphismProperty.Under.mk active
    (show FinPtd.of.{u} 2 ⟶ FinPtd.of ((cutAround.obj X).card + 2) from
      fun i => some (Fin.natAdd _ i))
    ⟨fun _ => Option.some_ne_none _, fun _ _ h => Fin.natAdd_injective _ _ (Option.some.inj h)⟩
  map {X Y} f := MorphismProperty.Under.homMk
    (show FinPtd.of.{u} _ ⟶ FinPtd.of _ from SemiInertFrom.keepMap id (cutAround.map f))
    (funext fun i => SemiInertFrom.keepMap_natAdd id _ i) fun i => by
      change SemiInertFrom.keepMap id (cutAround.map f) i ≠ none
      induction i using Fin.addCases with
      | left i =>
        rw [SemiInertFrom.keepMap, Fin.addCases_left]
        exact fun h => cutAround_map_ne_base f i (Option.map_eq_none_iff.1 h)
      | right i =>
    exact ne_of_eq_of_ne (SemiInertFrom.keepMap_natAdd id _ i) (Option.some_ne_none _)
  map_id X := MorphismProperty.Under.Hom.ext ((congrArg (SemiInertFrom.keepMap id)
    (cutAround.map_id X)).trans (SemiInertFrom.keepMap_id id _))
  map_comp {X Y Z} f g := MorphismProperty.Under.Hom.ext ((congrArg (SemiInertFrom.keepMap id)
    (cutAround.map_comp f g)).trans (funext (SemiInertFrom.keepMap_comp id _ _)))

/-- A step, or one of the two marked points, among the steps of an interval with ends. -/
def stepPos {n : ℕ} : Fin (n + 2) → MarkedPos Unit n :=
  Fin.addCases MarkedPos.elem fun i => if i = 0 then .marked () else .base

/-- This is a bijection. -/
theorem stepPos_bijective {n : ℕ} : Function.Bijective (stepPos (n := n)) := by
  have hl (i : Fin n) : stepPos (Fin.castAdd 2 i) = .elem i := Fin.addCases_left i
  have hr (i : Fin 2) : stepPos (Fin.natAdd n i) = if i = 0 then .marked () else .base :=
    Fin.addCases_right i
  constructor
  · intro x y h
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left j =>
        rw [hl, hl] at h
        exact congrArg _ (Sum.inr_injective (Option.some.inj h))
      | right j =>
        rw [hl, hr] at h
        split_ifs at h
        exact nomatch h
    | right i =>
      induction y using Fin.addCases with
      | left j =>
        rw [hl, hr] at h
        split_ifs at h
        exact nomatch h
      | right j =>
        rw [hr, hr] at h
        fin_cases i <;> fin_cases j
        · rfl
        · exact nomatch h
        · exact nomatch h
        · rfl
  · rintro (_ | _ | i)
    · exact ⟨_, hr 1⟩
    · exact ⟨_, hr 0⟩
    · exact ⟨_, hl i⟩

/-- It follows the maps of intervals. -/
theorem stepPos_keepMap {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y)
    (i : Fin ((cutAround.obj X).card + 2)) (j : Fin ((cutAround.obj Y).card + 2))
    (h : SemiInertFrom.keepMap id (cutAround.map f) i = some j) :
    stepPos j = (stepPos i).bind (MarkedFin.cut.map f) := by
  induction i using Fin.addCases with
  | left i =>
    rw [SemiInertFrom.keepMap, Fin.addCases_left] at h
    have e : (stepPos (Fin.castAdd 2 i)).bind (MarkedFin.cut.map f) = MarkedFin.cut.map f i := by
      rw [stepPos, Fin.addCases_left]
      rfl
    rw [e]
    have key : ∀ x : MarkedPos Unit (cutAround.obj Y).card,
        Option.map (Sum.elim (fun a => Fin.natAdd _ (id a)) (Fin.castAdd 2))
          ((MarkedPos.markBase x).relabel NMarked.otherPoint) = some j → stepPos j = x := by
      rintro (_ | _ | k) h
      · obtain rfl : Fin.natAdd _ 1 = j := Option.some.inj h
        exact Fin.addCases_right _
      · obtain rfl : Fin.natAdd _ 0 = j := Option.some.inj h
        exact Fin.addCases_right _
      · obtain rfl : Fin.castAdd 2 k = j := Option.some.inj h
        exact Fin.addCases_left _
    exact key _ h
  | right i =>
    obtain rfl : Fin.natAdd _ i = j :=
      Option.some.inj ((SemiInertFrom.keepMap_natAdd id _ i).symm.trans h)
    rw [stepPos, Fin.addCases_right, stepPos, Fin.addCases_right]
    split_ifs <;> rfl

/-- The sets with two points form a small category. -/
theorem small_twoPointed : Small.{0} TwoPointed.{u} := by
  let F : TwoPointed.{u} → Σ n : ℕ, (Fin 2 → Option (Fin n)) := fun P => ⟨P.right.card, P.hom⟩
  refine small_of_injective (f := F) ?_
  rintro ⟨⟨l, ⟨r⟩, h⟩, p⟩ ⟨⟨l', ⟨r'⟩, h'⟩, p'⟩ e
  obtain rfl : l = l' := Subsingleton.elim _ _
  obtain rfl : r = r' := congrArg Sigma.fst e
  obtain rfl : h = h' := eq_of_heq (Sigma.mk.inj e).2
  rfl

/-- **The steps with two marked points are cofinal.** -/
theorem isCofinal_nerveMap_steps : IsCofinal (nerveMap steps.{u}) := by
  have := small_twoPointed.{u}
  refine isCofinal_nerveMap_of_cutPoints.{u} (K := TwoPointed.{u}) steps.{u} fun a => ?_
  let P : Type := {j : Fin a.right.card // ∀ i : Fin 2, a.hom i ≠ some j}
  have hg {X : (DeltaN.{u} 1)ᵒᵖ} (g : a ⟶ steps.obj X) (j : Fin a.right.card) :
      ∃ x : Fin ((cutAround.obj X).card + 2), g.right j = some x :=
    Option.ne_none_iff_exists'.1 (g.prop_hom_right j)
  choose v hv using @hg
  have hm {X : (DeltaN.{u} 1)ᵒᵖ} (g : a ⟶ steps.obj X) (i : Fin 2) (j : Fin a.right.card)
      (h : a.hom i = some j) : g.right j = some (Fin.natAdd (cutAround.obj X).card i) :=
    (congrArg (Option.bind · g.right) h).symm.trans (congrFun (MorphismProperty.Under.w g) i)
  let E (X : (DeltaN.{u} 1)ᵒᵖ) (g : a ⟶ steps.obj X) (p : P) : Fin ((X.unop.shape 0).len + 2) :=
    placeOf (stepEquiv X.unop) (stepPos (v g p.1))
  have hE (X : (DeltaN.{u} 1)ᵒᵖ) : Function.Bijective (E X) := by
    constructor
    · intro g g' h
      refine MorphismProperty.Under.Hom.ext (funext fun j => ?_)
      by_cases hj : ∀ i : Fin 2, a.hom i ≠ some j
      · refine (hv g j).trans ((congrArg some ?_).trans (hv g' j).symm)
        exact stepPos_bijective.1 ((placeOf_bijective (stepEquiv X.unop)).1 (congrFun h ⟨j, hj⟩))
      · push Not at hj
        obtain ⟨i, hi⟩ := hj
        exact (hm g i j hi).trans (hm g' i j hi).symm
    · intro φ
      choose ψ hψ using fun p => ((placeOf_bijective (stepEquiv X.unop)).comp
        (stepPos_bijective (n := (cutAround.obj X).card))).2 (φ p)
      classical
      let r (j : Fin a.right.card) : Fin ((cutAround.obj X).card + 2) :=
        if h : ∃ i : Fin 2, a.hom i = some j then Fin.natAdd _ h.choose else
          ψ ⟨j, not_exists.1 h⟩
      have hr (i : Fin 2) (j : Fin a.right.card) (h : a.hom i = some j) : r j = Fin.natAdd _ i := by
        have h' : ∃ i : Fin 2, a.hom i = some j := ⟨i, h⟩
        refine (dif_pos h').trans (congrArg _ (a.prop.2 ?_))
        exact h'.choose_spec.trans h.symm
      let g : a ⟶ steps.obj X := MorphismProperty.Under.homMk
        (show FinPtd.of.{u} _ ⟶ FinPtd.of _ from fun j => some (r j))
        (funext fun i => by
          obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (a.prop.1 i)
          exact (congrArg (Option.bind · _) hj).trans (congrArg some (hr i j hj)))
        fun _ => Option.some_ne_none _
      refine ⟨g, funext fun p => Eq.trans ?_ (hψ p)⟩
      refine congrArg (fun x => placeOf (stepEquiv X.unop) (stepPos x)) ?_
      refine (Option.some.inj (hv g p.1)).symm.trans ?_
      exact dif_neg (not_exists.2 p.2)
  refine ⟨P, inferInstance, fun X => Equiv.ofBijective (E X) (hE X), fun {X Y} f g p => ?_⟩
  change placeOf (stepEquiv Y.unop) (stepPos (v (g ≫ steps.map f) p.1)) =
    SimplexCategory.II.map' (f.unop 0).toOrderHom (placeOf (stepEquiv X.unop) (stepPos (v g p.1)))
  rw [← placeOf_cutPos]
  refine congrArg (placeOf (stepEquiv Y.unop)) (stepPos_keepMap f (v g p.1) _ ?_)
  exact ((congrArg (Option.bind · (steps.map f).right) (hv g p.1)).symm.trans
    (hv (g ≫ steps.map f) p.1))

end InfinityCat.TwoPointed

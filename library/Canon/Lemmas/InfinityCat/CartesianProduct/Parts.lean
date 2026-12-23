import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.InfinityCat.OrderedElements
import Canon.Lemmas.SatakeTheory.NerveCartesian
import Mathlib.Order.ULift

/-!
# Pointed finite sets with a part

A part of a pointed finite set is a set of points other than the base point.  A morphism of pointed
finite sets with a part is a map of pointed finite sets for which every point that goes into the
part of the target lies in the part of the source.  These sets are fibred over pointed finite sets:
the cartesian morphisms are those from the inverse image of a part.

See more: Lurie, *Higher algebra*, Notation 2.4.1.2.

## Main definitions and results

* `InfinityCat.partsFunctor`: the parts of a pointed finite set, ordered by reverse inclusion.
* `InfinityCat.FinPart`: the pointed finite sets with a part.
* `InfinityCat.FinPart.pullback`: the morphisms from inverse images.
* `InfinityCat.FinPart.isCartesianEdge_hom`: they are cartesian.
* `InfinityCat.FinPart.isCartesianFibration_forget`
-/

universe u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat

/-- The parts of a pointed finite set, ordered by reverse inclusion.  A map sends a part to the
points all of whose inverse images lie in the part. -/
def partsFunctor : FinPtd.{u} ⥤ PartOrd.{u} where
  obj m := .of (ULift.{u} (Set (Fin m.card))ᵒᵈ)
  map {m n} α := PartOrd.ofHom ⟨fun S => ⟨OrderDual.toDual {j | ∀ i, α i = some j →
    i ∈ OrderDual.ofDual S.down}⟩, fun _ _ h j hj i hi => h (hj i hi)⟩
  map_id m := PartOrd.ext fun S => ULift.ext _ _ (Set.ext fun j =>
    ⟨fun h => h j rfl, fun h i hi => Option.some_injective _ hi ▸ h⟩)
  map_comp {l m n} α β := PartOrd.ext fun S => ULift.ext _ _ (Set.ext fun k => by
    refine ⟨fun h j hj i hi => h i (Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩), fun h i hi => ?_⟩
    obtain ⟨j, hij, hjk⟩ := Option.bind_eq_some_iff.1 hi
    exact h j hjk i hij)

/-- The pointed finite sets with a part. -/
abbrev FinPart : Type u := OrderedElements partsFunctor.{u}

namespace FinPart

/-- A part of a pointed finite set. -/
abbrev of (m : FinPtd.{u}) (S : Set (Fin m.card)) : FinPart.{u} := ⟨m, ⟨OrderDual.toDual S⟩⟩

/-- The functor that forgets the part. -/
abbrev forget : FinPart.{u} ⥤ FinPtd.{u} := OrderedElements.π partsFunctor

variable {m n : FinPtd.{u}}

/-- A map of pointed finite sets for which every point that goes into the part of the target lies in
the part of the source. -/
abbrev hom {S : Set (Fin m.card)} {T : Set (Fin n.card)} (α : m ⟶ n)
    (h : ∀ i, ∀ j ∈ T, α i = some j → i ∈ S) : of m S ⟶ of n T :=
  ⟨α, fun j hj i hi => h i j hj hi⟩

/-- The morphism from the inverse image of a part. -/
abbrev pullback (α : m ⟶ n) (T : Set (Fin n.card)) :
    of m {i | ∃ j ∈ T, α i = some j} ⟶ of n T :=
  hom α fun _ j hj h => ⟨j, hj, h⟩

/-- A morphism whose source has the inverse image of the part of the target is cartesian. -/
theorem isCartesianEdge_hom (α : m ⟶ n) {S : Set (Fin m.card)} {T : Set (Fin n.card)} (h)
    (hS : ∀ i ∈ S, ∃ j ∈ T, α i = some j) : IsCoCartesianEdge (opFunctor.map (nerveMap forget))
      (opObjEquiv.symm (ComposableArrows.mk₁ (hom α h : of m S ⟶ of n T))) := by
  refine (isCartesianEdge_iff_isCoCartesianEdge_op _).1
    ((SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).2 fun c g w hw => ?_)
  refine ⟨⟨w, fun j hj i hij => ?_⟩, ⟨rfl, Subtype.ext hw⟩, fun h hh => Subtype.ext hh.1⟩
  obtain ⟨k, hk, hjk⟩ := hS j hj
  exact g.2 hk i ((congrFun hw i).symm.trans (Option.bind_eq_some_iff.2 ⟨j, hij, hjk⟩))

/-- The pointed finite sets with a part are fibred over pointed finite sets. -/
theorem isCartesianFibration_forget : IsCartesianFibration (nerveMap forget.{u}) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨⟨n', T⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : n = n' := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) hxf
  exact ⟨ComposableArrows.mk₁ (pullback α (OrderDual.ofDual T.down)), ComposableArrows.ext₀ rfl,
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm,
    isCartesianEdge_hom α _ fun _ hi => hi⟩

end FinPart

end InfinityCat

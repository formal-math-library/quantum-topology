/-
A functor that collapses the segment of the square.
-/
import Canon.Lemmas.Links3.Khovanov.SquareFlow
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# A functor that collapses the segment of the square

The longest morphisms of the flow category of the square form a segment.  The functor that sends all
of them to one composite of two edges preserves the grading and is continuous.

* `Published3.CollapsedSquare.collapse`: this functor.
-/

open CategoryTheory StatementNotions StatementNotions.FlowCategory

namespace Published3.CollapsedSquare

/-- The number of zeros of the vertex of an object, as a functor. -/
def zeros : CubeFlowCategory.{0} 2 ⥤ Fin 3 where
  obj x := ⟨2 - x.vertex.weight, by omega⟩
  map {x y} f := homOfLE (by
    have h := card_dropped_add_weight f.1.1
    exact Fin.mk_le_mk.2 (by omega))

/-- A morphism of the cube flow category over a morphism of the cube. -/
noncomputable def overEdge {x y : CubeFlowCategory.{0} 2} (f : x.vertex ⟶ y.vertex) : x ⟶ y :=
  (pointSheet f, ⟨_, KhovanovFlow.faceCenter_mem (Finset.empty_subset _)⟩)

/-- The object over a vertex. -/
abbrev object (a b : Bool) : CubeFlowCategory.{0} 2 :=
  mk ⟨![a, b]⟩ PUnit.unit

/-- The first edge of the path. -/
noncomputable def first : object true true ⟶ object true false :=
  overEdge ⟨⟨by decide⟩⟩

/-- The second edge of the path. -/
noncomputable def second : object true false ⟶ object false false :=
  overEdge ⟨⟨by decide⟩⟩

/-- The functor that sends all of the square to one path. -/
noncomputable def collapse : CubeFlowCategory.{0} 2 ⥤ CubeFlowCategory.{0} 2 :=
  zeros ⋙ ComposableArrows.mk₂ first second

/-- The gradings of the objects along the path. -/
theorem weight_path (k : Fin 3) :
    ((ComposableArrows.mk₂ first second).obj k).vertex.weight = 2 - k := by
  fin_cases k <;> decide

/-- The functor preserves the grading. -/
theorem weight_obj (x : CubeFlowCategory.{0} 2) :
    (collapse.obj x).vertex.weight = x.vertex.weight :=
  (weight_path _).trans (Nat.sub_sub_self x.vertex.weight_le)

/-- The functor is constant on every space of morphisms. -/
theorem continuous_map (x y : CubeFlowCategory.{0} 2) :
    Continuous fun f : x ⟶ y => collapse.map f :=
  continuous_of_const fun f g =>
    congrArg (ComposableArrows.mk₂ first second).map (Subsingleton.elim (zeros.map f) (zeros.map g))

/-- All longest morphisms are sent to a composite. -/
theorem exists_comp_eq {x y : CubeFlowCategory.{0} 2} (f : x ⟶ y) (hx : x.vertex.weight = 2)
    (hy : y.vertex.weight = 0) : ∃ (z : CubeFlowCategory.{0} 2) (g : collapse.obj x ⟶ z)
      (h : z ⟶ collapse.obj y), z.vertex.weight = 1 ∧ g ≫ h = collapse.map f := by
  have h1 : zeros.obj x ≤ 1 := Fin.mk_le_mk.2 (by omega)
  have h2 : 1 ≤ zeros.obj y := Fin.mk_le_mk.2 (by omega)
  exact ⟨_, (ComposableArrows.mk₂ first second).map (homOfLE h1),
    (ComposableArrows.mk₂ first second).map (homOfLE h2), weight_path 1,
    ((ComposableArrows.mk₂ first second).map_comp _ _).symm⟩

end Published3.CollapsedSquare

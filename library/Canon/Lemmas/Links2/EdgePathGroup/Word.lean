import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The word of an edge path

The morphisms of the free groupoid on a graph are the edge paths of the graph, up to cancelling an
edge that is followed by its reverse. Each has a word in the free group on the edges.
-/

universe u v

open CategoryTheory

namespace Published2.QuiverEdgePathGroup

variable {V : Type u} [Quiver.{v} V]

/-- The functor on the free groupoid given by a map of the graph has the given value on an edge. -/
theorem lift_map_of {D : Type*} [Groupoid D] (φ : V ⥤q D) {a b : V} (e : a ⟶ b) :
    (Quiver.FreeGroupoid.lift φ).map ((Quiver.FreeGroupoid.of V).map e) = φ.map e :=
  Category.id_comp _

/-- Two functors on the free groupoid that agree on the edges are equal. -/
theorem freeGroupoid_ext {D : Type*} [Groupoid D] {F G : Quiver.FreeGroupoid V ⥤ D}
    (h : Quiver.FreeGroupoid.of V ⋙q F.toPrefunctor =
      Quiver.FreeGroupoid.of V ⋙q G.toPrefunctor) : F = G :=
  (Quiver.FreeGroupoid.lift_unique _ F h).trans (Quiver.FreeGroupoid.lift_unique _ G rfl).symm

/-- Two functors from the free groupoid to a group that agree on the edges agree on all edge
paths. -/
theorem map_eq_of_edges {G : Type*} [Group G] {E F : Quiver.FreeGroupoid V ⥤ SingleObj G}
    (h : ∀ (a b : V) (e : a ⟶ b), (show G from E.map ((Quiver.FreeGroupoid.of V).map e)) =
      (show G from F.map ((Quiver.FreeGroupoid.of V).map e)))
    {a b : Quiver.FreeGroupoid V} (p : a ⟶ b) : (show G from E.map p) = (show G from F.map p) := by
  have : E = F := by
    apply freeGroupoid_ext
    refine Prefunctor.ext (fun _ => rfl) fun a b e => ?_
    exact h a b e
  rw [this]

/-- The word of an edge path: the product of its edges, with an inverse for each edge through
which it runs backwards. As in every category with one object, the edge that comes first in the
path stands last in the product. -/
noncomputable def word : Quiver.FreeGroupoid V ⥤ SingleObj (FreeGroup (Quiver.Total V)) :=
  Quiver.FreeGroupoid.lift
    { obj := fun _ => SingleObj.star _
      map := fun {a b} e => FreeGroup.of (Quiver.Total.mk a b e) }

/-- The word of a single edge is that edge. -/
theorem word_of {a b : V} (e : a ⟶ b) :
    (show FreeGroup (Quiver.Total V) from word.map ((Quiver.FreeGroupoid.of V).map e)) =
      FreeGroup.of (Quiver.Total.mk a b e) :=
  lift_map_of _ e

/-- The word of an edge run through backwards is the inverse of that edge. -/
theorem word_inv_of {a b : V} (e : a ⟶ b) :
    (show FreeGroup (Quiver.Total V) from
      word.map (Groupoid.inv ((Quiver.FreeGroupoid.of V).map e))) =
      (FreeGroup.of (Quiver.Total.mk a b e))⁻¹ := by
  rw [Groupoid.inv_eq_inv, Functor.map_inv, SingleObj.inv_as_inv]
  exact congrArg (fun w : FreeGroup (Quiver.Total V) => w⁻¹) (word_of e)

/-- The relations of a 2-complex with graph `V` and 2-cells `r`, relative to a set `T` of edges:
the edges in `T` are trivial, and two edge paths that together bound a 2-cell have equal words. -/
def treeRelations (r : HomRel (Quiver.FreeGroupoid V)) (T : Set (Quiver.Total V)) :
    Set (FreeGroup (Quiver.Total V)) :=
  {w | ∃ e ∈ T, w = FreeGroup.of e} ∪
    {w | ∃ (a b : Quiver.FreeGroupoid V) (p q : a ⟶ b), r p q ∧
      w = (show FreeGroup (Quiver.Total V) from word.map p) *
        (show FreeGroup (Quiver.Total V) from word.map q)⁻¹}

end Published2.QuiverEdgePathGroup

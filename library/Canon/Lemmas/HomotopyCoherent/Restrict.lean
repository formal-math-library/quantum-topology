/-
The restriction of a homotopy coherent diagram to a convex set of objects.
-/
import Canon.HomotopyCoherent.Diagram
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# The restriction of a homotopy coherent diagram to a convex set of objects

Let `G` be a homotopy coherent diagram of pointed spaces on a category `C`, and let `S` be a set
of objects of `C` that is *convex*: if there are morphisms `x ⟶ y ⟶ z` and `x` and `z` lie in
`S`, then `y` lies in `S`.  The restriction of `G` to `S` keeps the spaces of `G` at the objects
of `S` and puts a point at the other objects; a sequence of composable morphisms between two
objects of `S` keeps its maps, and the other sequences get the constant maps.

A subset `T` of a convex set `S` that no morphism leaves inside `S` is convex, and so is its
complement in `S`, so the diagram restricts to both.

## Main definitions

* `HomotopyCoherentDiagram.IsConvex S`: the set `S` of objects is convex.
* `HomotopyCoherentDiagram.RestrictSpace X base S c`: the space of the restriction at `c`.
* `HomotopyCoherentDiagram.restrict G S hS`: the restriction of `G` to the convex set `S`.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

/-- The set `S` of objects of a category is convex: an object between two objects of `S`, with
a morphism from the first and a morphism to the second, lies in `S`. -/
def IsConvex (S : Set C) : Prop :=
  ∀ ⦃x y z : C⦄, Nonempty (x ⟶ y) → Nonempty (y ⟶ z) → x ∈ S → z ∈ S → y ∈ S

/-- The subset `T` of `S` is closed in `S` under the morphisms of the category: a morphism from
an object of `T` to an object of `S` ends in `T`. -/
def IsForwardClosedIn (T S : Set C) : Prop :=
  T ⊆ S ∧ ∀ ⦃x y : C⦄, Nonempty (x ⟶ y) → x ∈ T → y ∈ S → y ∈ T

/-- The set of all objects is convex. -/
theorem isConvex_univ : IsConvex (Set.univ : Set C) := fun _ _ _ _ _ _ _ => trivial

/-- A subset that is closed in a convex set under the morphisms is convex. -/
theorem IsForwardClosedIn.isConvex {T S : Set C} (h : IsForwardClosedIn T S) (hS : IsConvex S) :
    IsConvex T := fun _ _ _ hxy hyz hx hz => h.2 hxy hx (hS hxy hyz (h.1 hx) (h.1 hz))

/-- The complement in a convex set of a subset closed under the morphisms is convex. -/
theorem IsForwardClosedIn.isConvex_diff {T S : Set C} (h : IsForwardClosedIn T S)
    (hS : IsConvex S) : IsConvex (S \ T) := fun _ _ _ hxy hyz hx hz =>
  ⟨hS hxy hyz hx.1 hz.1, fun hy => hz.2 (h.2 hyz hy hz.1)⟩

variable (X : C → Type w) (base : ∀ c, X c)

/-- The space at the object `c` of the restriction to the set `S` of a diagram with the spaces
`X` and the base points `base`: the space `X c` if `c` lies in `S`, and the base point of `X c`
alone otherwise. -/
def RestrictSpace (S : Set C) (c : C) : Type w :=
  {a : X c // c ∈ S ∨ a = base c}

namespace RestrictSpace

instance topologicalSpace [∀ c, TopologicalSpace (X c)] (S : Set C) (c : C) :
    TopologicalSpace (RestrictSpace X base S c) :=
  instTopologicalSpaceSubtype

/-- The base point of the space of a restriction. -/
def pt (S : Set C) (c : C) : RestrictSpace X base S c :=
  ⟨base c, Or.inr rfl⟩

variable {X base}

omit [Category.{v} C] in
/-- A point of the space of a restriction at an object outside the set is the base point. -/
theorem eq_pt_of_notMem {S : Set C} {c : C} (hc : c ∉ S) (a : RestrictSpace X base S c) :
    a = pt X base S c :=
  Subtype.ext (a.2.resolve_left hc)

end RestrictSpace

variable {X base} [∀ c, TopologicalSpace (X c)]

open Classical in
/-- The map of a sequence of composable morphisms in the restriction of a diagram to a set of
objects: the map of the diagram if the sequence starts and ends in the set, and the constant
map to the base point otherwise. -/
noncomputable def restrictMap (G : HomotopyCoherentDiagram X base) (S : Set C) {x y : C}
    (p : Quiver.Path x y) :
    C((Fin (p.length - 1) → unitInterval) × RestrictSpace X base S x,
      RestrictSpace X base S y) :=
  if h : x ∈ S ∧ y ∈ S then
    ⟨fun q => ⟨G.map p (q.1, q.2.1), Or.inl h.2⟩,
      ((G.map p).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  else ContinuousMap.const _ (RestrictSpace.pt X base S y)

/-- Between two objects of the set, the map of a sequence in the restriction is the map of the
diagram. -/
theorem restrictMap_of_mem (G : HomotopyCoherentDiagram X base) {S : Set C} {x y : C}
    (p : Quiver.Path x y) (hx : x ∈ S) (hy : y ∈ S) (t : Fin (p.length - 1) → unitInterval)
    (a : RestrictSpace X base S x) :
    (restrictMap G S p (t, a)).1 = G.map p (t, a.1) := by
  rw [restrictMap, dif_pos ⟨hx, hy⟩]
  rfl

/-- A sequence that does not start and end in the set has the constant map to the base point in
the restriction. -/
theorem restrictMap_of_not (G : HomotopyCoherentDiagram X base) {S : Set C} {x y : C}
    (p : Quiver.Path x y) (h : ¬ (x ∈ S ∧ y ∈ S)) (t : Fin (p.length - 1) → unitInterval)
    (a : RestrictSpace X base S x) :
    restrictMap G S p (t, a) = RestrictSpace.pt X base S y := by
  rw [restrictMap, dif_neg h]
  rfl

/-- The value of the map of a sequence in the restriction: the value of the map of the diagram,
or the base point if the sequence does not end in the set. -/
theorem val_restrictMap (G : HomotopyCoherentDiagram X base) {S : Set C} {x y : C}
    (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
    (a : RestrictSpace X base S x) :
    (restrictMap G S p (t, a)).1 = G.map p (t, a.1) ∨
      (y ∉ S ∧ (restrictMap G S p (t, a)).1 = base y) := by
  by_cases hy : y ∈ S
  · by_cases hx : x ∈ S
    · exact Or.inl (restrictMap_of_mem G p hx hy t a)
    · refine Or.inl ?_
      rw [restrictMap_of_not G p (fun h => hx h.1), a.2.resolve_left hx, G.map_base]
      rfl
  · exact Or.inr ⟨hy, by rw [restrictMap_of_not G p (fun h => hy h.2)]; rfl⟩

/-- In the restriction to a set that contains the end of a sequence, the map of the sequence is
the map of the diagram. -/
theorem restrictMap_val_of_mem (G : HomotopyCoherentDiagram X base) {S : Set C} {x y : C}
    (p : Quiver.Path x y) (hy : y ∈ S) (t : Fin (p.length - 1) → unitInterval)
    (a : RestrictSpace X base S x) :
    (restrictMap G S p (t, a)).1 = G.map p (t, a.1) :=
  (val_restrictMap G p t a).resolve_right fun h => h.1 hy

/-- The **restriction** of a homotopy coherent diagram `G` to a convex set `S` of objects: the
diagram with the spaces of `G` at the objects of `S` and one-point spaces at the other objects,
in which a sequence of composable morphisms from an object of `S` to an object of `S` has the
maps of `G`, and every other sequence has the constant maps to the base point. -/
noncomputable def restrict (G : HomotopyCoherentDiagram X base) (S : Set C) (hS : IsConvex S) :
    HomotopyCoherentDiagram (RestrictSpace X base S) (RestrictSpace.pt X base S) where
  map p := restrictMap G S p
  map_base {x y} p t := by
    refine Subtype.ext ?_
    rcases val_restrictMap G p t (RestrictSpace.pt X base S x) with h | h
    · exact h.trans (G.map_base p t)
    · exact h.2
  map_nil x t a := by
    refine Subtype.ext ?_
    by_cases hx : x ∈ S
    · exact (restrictMap_of_mem G _ hx hx t a).trans (G.map_nil x t a.1)
    · rw [restrictMap_of_not G _ (fun h => hx h.1), RestrictSpace.eq_pt_of_notMem hx a]
  map_zero {x y z} p q t a ht := by
    refine Subtype.ext ?_
    by_cases hz : z ∈ S
    · rw [restrictMap_val_of_mem G _ hz, restrictMap_val_of_mem G _ hz]
      by_cases hx : x ∈ S
      · have hy : y ∈ S := hS ⟨composePath p⟩ ⟨composePath q⟩ hx hz
        rw [restrictMap_of_mem G p hx hy]
        exact G.map_zero p q t a.1 ht
      · rw [restrictMap_of_not G p (fun h => hx h.1), a.2.resolve_left hx, G.map_base]
        exact (G.map_base _ _).symm
    · rw [restrictMap_of_not G _ (fun h => hz h.2), restrictMap_of_not G _ (fun h => hz h.2)]
  map_one {w x y z z'} p f g q t a ht := by
    refine Subtype.ext ?_
    by_cases hz : z' ∈ S
    · rw [restrictMap_val_of_mem G _ hz, restrictMap_val_of_mem G _ hz]
      exact G.map_one p f g q t a.1 ht
    · rw [restrictMap_of_not G _ (fun h => hz h.2), restrictMap_of_not G _ (fun h => hz h.2)]
  map_id_first {x y} q t a := by
    refine Subtype.ext ?_
    by_cases hy : y ∈ S
    · rw [restrictMap_val_of_mem G _ hy, restrictMap_val_of_mem G _ hy]
      exact G.map_id_first q t a.1
    · rw [restrictMap_of_not G _ (fun h => hy h.2), restrictMap_of_not G _ (fun h => hy h.2)]
  map_id_middle {x y z} p q t a hp hq := by
    refine Subtype.ext ?_
    by_cases hz : z ∈ S
    · rw [restrictMap_val_of_mem G _ hz, restrictMap_val_of_mem G _ hz]
      exact G.map_id_middle p q t a.1 hp hq
    · rw [restrictMap_of_not G _ (fun h => hz h.2), restrictMap_of_not G _ (fun h => hz h.2)]
  map_id_last {x y} p t a := by
    refine Subtype.ext ?_
    by_cases hy : y ∈ S
    · rw [restrictMap_val_of_mem G _ hy, restrictMap_val_of_mem G _ hy]
      exact G.map_id_last p t a.1
    · rw [restrictMap_of_not G _ (fun h => hy h.2), restrictMap_of_not G _ (fun h => hy h.2)]

end HomotopyCoherentDiagram

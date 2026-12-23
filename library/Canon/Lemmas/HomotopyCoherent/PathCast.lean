/-
Images of sequences of composable morphisms under functors that agree on objects.
-/
import Canon.Lemmas.HomotopyCoherent.PullbackHomeomorph

/-!
# Functors that agree on objects, and homotopy coherent diagrams

Two functors into a category with at most one morphism between two objects that take the same
values on objects send a sequence of composable morphisms to the same sequence, up to the
equalities of the objects. The same holds for one functor and the identity, on the sequences
that end at an object which the functor fixes, if the functor fixes the source of every
morphism whose target it fixes. Consequently the maps of a homotopy coherent diagram on the two
images of a sequence agree up to these equalities.

## Main results

* `HomotopyCoherentDiagram.mapPath_eq_cast_of_obj_eq`: the images of a sequence under two
  functors that agree on objects.
* `HomotopyCoherentDiagram.mapPath_eq_cast_of_obj_eq_self`: the image of a sequence between
  objects fixed by a functor.
* `HomotopyCoherentDiagram.map_mapPath_of_obj_eq`,
  `HomotopyCoherentDiagram.map_eq_cast_map_mapPath_of_obj_eq_self`: the maps of a diagram on
  these images.
-/

universe v v' u u' w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [Quiver.IsThin D]

omit [Category.{v} C] [Category.{v'} D] [Quiver.IsThin D] in
/-- Adding a morphism moved along equalities of its ends to a sequence moved along equalities
of its ends is moving the sequence with the morphism added. -/
theorem cast_cons_cast {U : Type u} [Quiver.{v} U] {x x' y y' z z' : U} (hx : x' = x)
    (hy : y' = y) (hz : z' = z) (P : Quiver.Path x' y') (g : y' ⟶ z') :
    (P.cast hx hy).cons (g.cast hy hz) = (P.cons g).cast hx hz := by
  subst hx hy hz
  rfl

/-- Two functors into a category with at most one morphism between two objects that agree on
objects send a sequence of composable morphisms to the same sequence, up to the equalities of
the objects. -/
theorem mapPath_eq_cast_of_obj_eq (E₁ E₂ : C ⥤ D) (h : ∀ c, E₁.obj c = E₂.obj c) {x : C} :
    ∀ {y : C} (p : Quiver.Path x y),
      E₁.toPrefunctor.mapPath p = (E₂.toPrefunctor.mapPath p).cast (h x).symm (h y).symm
  | _, .nil => (Quiver.Path.cast_nil (h x).symm).symm
  | z, .cons (b := y) p f =>
    (congrArg₂ (fun (P : Quiver.Path (E₁.obj x) (E₁.obj y)) (g : E₁.obj y ⟶ E₁.obj z) => P.cons g)
      (mapPath_eq_cast_of_obj_eq E₁ E₂ h p)
      (Subsingleton.elim (E₁.map f) ((E₂.map f).cast (h y).symm (h z).symm))).trans
      (cast_cons_cast (h x).symm (h y).symm (h z).symm _ _)

/-- A functor on a category with at most one morphism between two objects that fixes the source
of every morphism whose target it fixes sends a sequence of composable morphisms that ends at
an object which it fixes to the same sequence, up to the equalities of the objects. -/
theorem mapPath_eq_cast_of_obj_eq_self (E : D ⥤ D)
    (hcl : ∀ {u v : D}, (u ⟶ v) → E.obj v = v → E.obj u = u) {x : D} :
    ∀ {y : D} (p : Quiver.Path x y) (hx : E.obj x = x) (hy : E.obj y = y),
      E.toPrefunctor.mapPath p = p.cast hx.symm hy.symm
  | _, .nil, hx, _ => (Quiver.Path.cast_nil hx.symm).symm
  | z, .cons (b := y) p f, hx, hz =>
    (congrArg₂ (fun (P : Quiver.Path (E.obj x) (E.obj y)) (g : E.obj y ⟶ E.obj z) => P.cons g)
      (mapPath_eq_cast_of_obj_eq_self E hcl p hx (hcl f hz))
      (Subsingleton.elim (E.map f) (f.cast (hcl f hz).symm hz.symm))).trans
      (cast_cons_cast hx.symm (hcl f hz).symm hz.symm _ _)

variable {X : D → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}
  (G : HomotopyCoherentDiagram X base)

/-- The maps of a homotopy coherent diagram on the images of a sequence of composable morphisms
under two functors that agree on objects are equal, up to the equalities of the objects. -/
theorem map_mapPath_of_obj_eq (E₁ E₂ : C ⥤ D) (h : ∀ c, E₁.obj c = E₂.obj c) {x y : C}
    (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X (E₂.obj x)) :
    G.map (E₁.toPrefunctor.mapPath p) (fun j => t j, cast (congrArg X (h x).symm) a) =
      cast (congrArg X (h y).symm) (G.map (E₂.toPrefunctor.mapPath p) (fun j => t j, a)) := by
  rw [mapPath_eq_cast_of_obj_eq E₁ E₂ h p]
  exact map_cast G (h x).symm (h y).symm _ t a

/-- The map of a homotopy coherent diagram on a sequence of composable morphisms between
objects that a functor fixes is the map of the image of the sequence under the functor, up to
the equalities of the objects. -/
theorem map_eq_cast_map_mapPath_of_obj_eq_self (E : D ⥤ D)
    (hcl : ∀ {u v : D}, (u ⟶ v) → E.obj v = v → E.obj u = u) {x y : D} (p : Quiver.Path x y)
    (hx : E.obj x = x) (hy : E.obj y = y) (t : ℕ → unitInterval) (a : X (E.obj x)) :
    G.map p (fun j => t j, cast (congrArg X hx) a) =
      cast (congrArg X hy) (G.map (E.toPrefunctor.mapPath p) (fun j => t j, a)) := by
  have hq : (E.toPrefunctor.mapPath p).cast hx hy = p := by
    rw [mapPath_eq_cast_of_obj_eq_self E hcl p hx hy, Quiver.Path.cast_cast]
    rfl
  exact (congrArg (fun P : Quiver.Path x y => G.map P (fun j => t j, cast (congrArg X hx) a))
    hq).symm.trans (map_cast G hx hy (E.toPrefunctor.mapPath p) t a)

end HomotopyCoherentDiagram

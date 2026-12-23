/-
The mapping path fibration in the proofs and officially.
-/
import Canon.Models.WeakEquivalence.Lifting
import Canon.Published2.PathFibration

/-!
# The mapping path fibration

The proofs on weak equivalences factor a continuous map `f : X → Y` through its mapping path space,
`WeakEquivalence.PathSpace f`.  It is the official space `Published2.PathFibration.Space f`, and the
maps from `X`, to `X` and to `Y` are the official ones, for every continuous map.

## Main definitions and results

* `Published2.Links.PathFibration.spaceHomeomorph`: the spaces agree.
* `Published2.Links.PathFibration.proj_comp`, `Published2.Links.PathFibration.source_comp`,
  `Published2.Links.PathFibration.comp_incl`: the maps agree.
* `Published2.Links.PathFibration.pathSpaceIso`, `Published2.Links.PathFibration.pathSpaceIso_proj`:
  the same for morphisms of the category of topological spaces.
-/

universe u

open CategoryTheory Published2.PathFibration

namespace Published2.Links.PathFibration

section Space

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- **The mapping path spaces agree.** -/
def spaceHomeomorph : WeakEquivalence.PathSpace f ≃ₜ Space f :=
  Homeomorph.refl {z : X × C(unitInterval, Y) // z.2 0 = f z.1}

/-- The fibrations over `Y` agree. -/
theorem proj_comp :
    (proj f).comp (spaceHomeomorph f : C(WeakEquivalence.PathSpace f, Space f)) =
      WeakEquivalence.PathSpace.proj f :=
  rfl

/-- The maps to `X` that forget the path agree. -/
theorem source_comp :
    (source f).comp (spaceHomeomorph f : C(WeakEquivalence.PathSpace f, Space f)) =
      WeakEquivalence.PathSpace.retr f :=
  rfl

/-- The maps from `X` by constant paths agree. -/
theorem comp_incl :
    (spaceHomeomorph f : C(WeakEquivalence.PathSpace f, Space f)).comp
      (WeakEquivalence.PathSpace.incl f) = incl f :=
  rfl

end Space

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The mapping path space of a morphism of topological spaces is the official one. -/
def pathSpaceIso : WeakEquivalence.pathSpace f ≅ TopCat.of (Space f.hom) :=
  TopCat.isoOfHomeo (spaceHomeomorph f.hom)

/-- The mapping path fibration of a morphism of topological spaces is the official one. -/
theorem pathSpaceIso_proj :
    (pathSpaceIso f).hom ≫ TopCat.ofHom (proj f.hom) = WeakEquivalence.pathProj f :=
  rfl

end Published2.Links.PathFibration

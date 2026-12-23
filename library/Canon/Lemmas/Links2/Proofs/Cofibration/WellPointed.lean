import Canon.Published2.WellPointedSpaces
import Canon.Topology.Homotopy.WellPointed

/-!
# The category of well-pointed spaces

The objects of `PointedCGWHTop` are compactly generated weak Hausdorff spaces with a base point.
`PointedCGWHTop.isWellPointed` says that the base point is nondegenerate, and `WellPointedCGWHTop`
is the category of the spaces with this property. The official property is one of all based spaces,
and the official category of well-pointed compactly generated spaces is equivalent to this category.

## Main results

* `Published2.Links.Cofibration.toPointedTop`: the based space of an object of `PointedCGWHTop`.
* `Published2.Links.Cofibration.isWellPointed_iff`: the properties agree.
* `Published2.Links.Cofibration.wellPointedEquivalence`: the categories are equivalent.
-/

universe u

open CategoryTheory

namespace Published2.Links.Cofibration

/-- The based space of a compactly generated weak Hausdorff space with a base point. -/
def toPointedTop : PointedCGWHTop.{u, u} ⥤ PointedTopCat.{u} :=
  Under.post (ObjectProperty.ι _ ⋙ CompactlyGenerated.compactlyGeneratedToTop)

/-- **Well-pointed spaces agree**: the base point of a compactly generated weak Hausdorff space is
nondegenerate exactly when the based space is an official well-pointed compactly generated space. -/
theorem isWellPointed_iff (X : PointedCGWHTop.{u, u}) :
    PointedCGWHTop.isWellPointed X ↔ WellPointedSpaces.isWellPointed (toPointedTop.obj X) :=
  ⟨fun h => ⟨X.right.obj.is_compactly_generated, X.right.property, h⟩, fun h => h.2.2⟩

/-- The based space of a well-pointed space, as an object of the official category. -/
def toWellPointedTop : WellPointedCGWHTop.{u, u} ⥤ WellPointedSpaces.WellPointedTop.{u} :=
  WellPointedSpaces.isWellPointed.lift (ObjectProperty.ι _ ⋙ toPointedTop) fun X =>
    (isWellPointed_iff X.obj).1 X.property

/-- The based maps are those between the based spaces. -/
def fullyFaithfulToPointedTop : toPointedTop.{u}.FullyFaithful :=
  .under _ _ ((ObjectProperty.fullyFaithfulι _).comp
    CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop)

/-- The maps of well-pointed spaces are those between the based spaces. -/
def fullyFaithfulToWellPointedTop : toWellPointedTop.{u}.FullyFaithful where
  preimage f := ObjectProperty.homMk (fullyFaithfulToPointedTop.preimage f.hom)

instance : toWellPointedTop.{u}.EssSurj where
  mem_essImage := by
    rintro ⟨Y, hY, hw, hc⟩
    let X : PointedCGWHTop.{u, u} :=
      Under.mk (Y := ⟨CompactlyGenerated.of.{u} Y.right, hw⟩)
        (ObjectProperty.homMk (ConcreteCategory.ofHom Y.hom.hom))
    exact ⟨⟨X, hc⟩, ⟨Iso.refl _⟩⟩

/-- **The categories of well-pointed spaces agree**: the equivalence takes a well-pointed compactly
generated weak Hausdorff space to its based space. -/
noncomputable def wellPointedEquivalence :
    WellPointedCGWHTop.{u, u} ≌ WellPointedSpaces.WellPointedTop.{u} :=
  have : toWellPointedTop.{u}.IsEquivalence :=
    { faithful := fullyFaithfulToWellPointedTop.faithful
      full := fullyFaithfulToWellPointedTop.full }
  toWellPointedTop.asEquivalence

end Published2.Links.Cofibration

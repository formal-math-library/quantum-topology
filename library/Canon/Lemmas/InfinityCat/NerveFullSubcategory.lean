import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The nerve of a full subcategory

The nerve of the full subcategory of a category on a class of objects is the full simplicial
subset of the nerve on the vertices of that class.

## Main definitions

* `InfinityCat.fullToNerve`, `InfinityCat.nerveToFull`: the inverse isomorphisms.
* `InfinityCat.toNerveFull`: a map into the nerve of a full subcategory.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

/-- The vertices of a nerve at the objects of a class. -/
def nerveVertices : Set ((nerve C : SSet.{max u v}) _⦋0⦌) :=
  {x | P (nerveEquiv x)}

/-- A chain in the full simplicial subset, as a chain in the full subcategory. -/
def fullToNerve :
    (fullSubcomplex (nerve C) (nerveVertices P) : SSet.{max u v}) ⟶ nerve P.FullSubcategory where
  app d := ↾fun x => P.lift (x.1 : ComposableArrows C d.unop.len)
    fun i => x.2 (SimplexCategory.const ⦋0⦌ d.unop i)
  naturality _ _ _ := rfl

/-- A chain in the full subcategory, as a chain in the full simplicial subset. -/
def nerveToFull :
    (nerve P.FullSubcategory : SSet.{max u v}) ⟶ fullSubcomplex (nerve C) (nerveVertices P) :=
  Subcomplex.lift (nerveMap P.ι) (range_le_fullSubcomplex _ fun x => (nerveEquiv x).property)

/-- The isomorphism lies over the nerve of the inclusion. -/
theorem nerveToFull_ι :
    nerveToFull P ≫ (fullSubcomplex (nerve C) (nerveVertices P)).ι = nerveMap P.ι :=
  rfl

/-- Both ways around give the identity of the full simplicial subset. -/
theorem fullToNerve_nerveToFull : fullToNerve P ≫ nerveToFull P = 𝟙 _ :=
  rfl

/-- Both ways around give the identity of the nerve of the full subcategory. -/
theorem nerveToFull_fullToNerve : nerveToFull P ≫ fullToNerve P = 𝟙 _ :=
  rfl

/-- A map to the nerve of a category that takes the vertices into a class of objects, as a map to
the nerve of the full subcategory on that class. -/
def toNerveFull {X : SSet.{max u v}} (φ : X ⟶ nerve C)
    (h : ∀ x : X _⦋0⦌, P (nerveEquiv (φ.app _ x))) : X ⟶ nerve P.FullSubcategory :=
  Subcomplex.lift φ (range_le_fullSubcomplex (P := nerveVertices P) φ h) ≫ fullToNerve P

/-- The map to the full subcategory lies over the given one. -/
theorem toNerveFull_ι {X : SSet.{max u v}} (φ : X ⟶ nerve C)
    (h : ∀ x : X _⦋0⦌, P (nerveEquiv (φ.app _ x))) : toNerveFull P φ h ≫ nerveMap P.ι = φ :=
  rfl

end InfinityCat

end

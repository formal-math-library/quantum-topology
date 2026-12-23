/-
Spaces of families of members over topological simplices.
-/
import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace

/-!
# Spaces of families of members

In the proofs a class of families says which functions on topological spaces are families, and the
families over the topological simplices form a simplicial set.  The families are a presheaf on
topological spaces, and the simplicial set is the restriction of this presheaf to the simplices.

## Main definitions

* `Published2.Links.RepresentingSpace.families F`: the families of a class, as a presheaf.

## Main results

* `Published2.Links.RepresentingSpace.space_eq`
-/

open CategoryTheory CobordismProgram.Submanifolds

namespace Published2.Links.RepresentingSpace

/-- The families of a class of the proofs, as a presheaf on topological spaces. -/
def families {M : Type} (F : FamilyClass M) : TopCat.{0}ᵒᵖ ⥤ Type where
  obj P := {v : P.unop → M // F.IsMember v}
  map f := ↾fun v ↦ ⟨v.1 ∘ f.unop, F.comp v.2 f.unop.hom⟩

/-- **Spaces of families.**  The simplicial set of the families of a class in the proofs is the
restriction of the presheaf of these families to the topological simplices. -/
theorem space_eq {M : Type} (F : FamilyClass M) :
    F.space = SimplexCategory.toTop₀.op ⋙ families F :=
  rfl

end Published2.Links.RepresentingSpace

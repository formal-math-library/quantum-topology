import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Pseudofunctors with codiscrete values

For maps `φ f : A c → A d`, one for every arrow `f : d ⟶ c` of a category and subject to no law,
there is a pseudofunctor whose values are the codiscrete categories on the sets `A c` and whose
functors are given by these maps on the objects.  It is not strict in general.

## Main definition

* `Published2.codiscretePseudofunctor`
-/

namespace Published2

universe w v u

open CategoryTheory Bicategory Opposite

variable {C : Type u} [Category.{v} C]

/-- The pseudofunctor with codiscrete values that any maps of sets give. -/
def codiscretePseudofunctor (A : C → Type w) (φ : ∀ ⦃c d : C⦄, (d ⟶ c) → A c → A d) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, w} :=
  have s {X : Cat.{0, w}} {B : Type w} (F G : X ⟶ Cat.of (Codiscrete B)) (p q : F ⟶ G) : p = q := by
    ext
    rfl
  pseudofunctorOfIsLocallyDiscrete (fun c => Cat.of (Codiscrete (A c.as.unop)))
    (fun f => (Codiscrete.functorOfFun (φ f.as.unop)).toCatHom)
    (fun _ => Cat.Hom.isoMk Codiscrete.natIso) (fun _ _ => Cat.Hom.isoMk Codiscrete.natIso)
    (fun _ _ _ => s _ _ _ _) (fun _ => s _ _ _ _) (fun _ => s _ _ _ _)

end Published2

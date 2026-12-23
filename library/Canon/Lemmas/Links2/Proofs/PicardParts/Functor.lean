/-
The maximal Picard subgroupoids of the targets of field theories.
-/
import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart
import Canon.Published2.PicardPart

/-!
# The maximal Picard subgroupoids of the targets of field theories

The proofs about invertible field theories take the maximal Picard subgroupoid as a functor on
the targets of field theories, the symmetric monoidal complete `n`-fold Segal spaces.  The
published functor is defined on all diagrams on Segal's category `Γ`.  The first functor is the
restriction of the second one.

## Main statements

* `Published2.Links.PicardParts.picardFunctor_eq`: the functor on the targets is the published
  functor, restricted along the inclusion.
-/

universe u

open CategoryTheory HigherCat CobordismProgram

namespace Published2.Links.PicardParts

/-- The inclusion of the targets of field theories into all diagrams on `Γ`. -/
def inclusion (n : ℕ) : Target.{u} n ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  ObjectProperty.ι _

/-- **The maximal Picard subgroupoid of a target.**  The functor on the targets of field theories
is the restriction of the published functor on all diagrams on `Γ`. -/
theorem picardFunctor_eq (n : ℕ) :
    picardFunctor.{u} n = inclusion n ⋙ picardPart n :=
  rfl

end Published2.Links.PicardParts

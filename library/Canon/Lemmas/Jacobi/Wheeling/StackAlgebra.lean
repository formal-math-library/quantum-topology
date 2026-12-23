import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.ProductLaws
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GradedMonoid

/-!
# The stacking algebra of Jacobi diagrams on strands and plain colours

The space of Jacobi diagrams whose sites are strands and plain free colours is an algebra under
the stacking product: along every strand the legs of the first factor come first, and at the
free colours the product is the disjoint union. The parts of given degree form a grading. The
condition on the kinds of the sites is carried by an instance of `Fact`; on a skeleton of
strands the ring is the one of `Jacobi.TangleSpace.strandRing`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The ring of Jacobi diagrams on strands and plain colours: the product is the stacking
product, the unit is the class of the empty diagram. -/
instance stackRing : Ring (TangleSpace k κ) :=
  { (inferInstance : AddCommGroup (TangleSpace k κ)) with
    mul := fun a b => stack k κ hκ.out a b
    one := of k κ (empty S)
    left_distrib := fun a b c => map_add _ b c
    right_distrib := fun a b c => LinearMap.map_add₂ _ a b c
    zero_mul := fun a => LinearMap.map_zero₂ _ a
    mul_zero := fun a => map_zero _
    mul_assoc := fun a b c => stack_assoc k κ hκ.out a b c
    one_mul := fun a => stack_empty_left k κ hκ.out a
    mul_one := fun a => stack_empty_right k κ hκ.out a }

/-- The algebra of Jacobi diagrams on strands and plain colours over the ring of scalars: the
stacking product is bilinear. -/
instance stackAlgebra : Algebra k (TangleSpace k κ) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (stack k κ hκ.out) r a b)
    (fun r a b => map_smul (stack k κ hκ.out a) r b)

/-- The parts of given degree form a graded monoid under the stacking product: the empty
diagram has degree zero, and the degrees of two factors add up. -/
instance stackGradedMonoid : SetLike.GradedMonoid (degreePart k κ) where
  one_mem := of_empty_mem_degreePart k κ
  mul_mem := fun _ _ _ _ ha hb => stack_mem_degreePart k κ hκ.out ha hb

/-- The unit of the stacking algebra is the class of the empty diagram. -/
theorem stack_one_def : (1 : TangleSpace k κ) = of k κ (empty S) :=
  rfl

/-- The product of the classes of two diagrams is the class of the stacked diagram. -/
theorem of_mul_of (D E : TangleDiagram S) : of k κ D * of k κ E = of k κ (D.stack E) :=
  stack_of_of k κ hκ.out D E

end TangleSpace

end Jacobi

end

/-
The elements of a group in its von Neumann algebra.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.GroupAlgebra
import Canon.Other.Proofs.Lemmas.Subfactor.GroupIndex

/-!
# The elements of a group in its von Neumann algebra

The von Neumann algebras of a group in the proofs and in the official sense are equal.  The proofs
give a group element its left translation in this algebra, and so does the official homomorphism
from the group to the unitary elements.

## Main statement

* `Published2.Links.GroupAlgebra.translation_eq`
-/

namespace Published2.Links.GroupAlgebra

/-- The left translation by a group element in the von Neumann algebra of the group, as the proofs
define it, is the official unitary element given by the group element, for every group. -/
theorem translation_eq {G : Type*} [Group G] (g : G) :
    Canon.GroupAlgebra.translation g = (GroupVonNeumann.ofGroup G g).1 :=
  rfl

end Published2.Links.GroupAlgebra

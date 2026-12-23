import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.SlopeOperators
import Canon.Published2.FourHoledSphere

/-!
# The commutator relation of the four-holed sphere

The proofs attach to a simple closed curve of the four-punctured sphere a constant, minus the
polynomial in the boundary curves in the official commutator relation.
-/

namespace Published2.Links.FourHoledSphere

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- **The relation of three curves that pairwise meet in two points** is the official commutator
relation, for all elements of all algebras. -/
theorem slopeTriangleRel_iff (q : Rˣ) (T : Canon.Skein.SlopeTriangle B) :
    T.Rel q ↔ Published2.FourHoledSphere.CommutatorRelation q T.1.elem T.2.1.elem T.2.2.elem
      (-T.2.2.const) := by
  rw [Published2.FourHoledSphere.CommutatorRelation, smul_neg, sub_neg_eq_add]
  rfl

end Published2.Links.FourHoledSphere

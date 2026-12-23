import Canon.Lemmas.Links3.Proofs.CharacterVariety.SUTwoClasses
import Canon.Published3.Goldman.SurfaceGenerators

/-!
# Standard generators of a surface group

The proofs on character varieties index the letters of a surface group by pairs, the official
definition by a sum.  The elements that satisfy the two definitions are the same.
-/

namespace Published3.Links

/-- **Standard generators.** Two families of elements of a group are standard generators of a
surface group in the sense of the proofs exactly when they are in the official sense. -/
theorem isStandardSurfaceGenerators_iff_isSurfaceGenerators {π : Type*} [Group π] {g : ℕ}
    (a b : Fin g → π) :
    Canon.CharacterVariety.IsStandardSurfaceGenerators a b ↔ IsSurfaceGenerators a b :=
  SUTwoClasses.isStandardSurfaceGenerators_iff a b

end Published3.Links

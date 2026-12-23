/-
The Lie superalgebra G(3): the one of the proofs and the official notion.
-/
import Canon.Lemmas.LieSuper.GThree

/-!
# The Lie superalgebra `G(3)`

The proofs use the Lie superalgebra `LieSuperalgebraB.gThree` over a field.  The official
`LieSuperalgebraB.IsGThree` is a property of Lie superalgebras, and holds exactly for those that
are isomorphic to it.

## Main results

* `Published2.Links.LieSuper.isGThree_iff_isIsomorphic_gThree`
-/

namespace Published2.Links.LieSuper

open LieSuperalgebraB

/-- A Lie superalgebra over any field is `G(3)` in the official sense if and only if it is
isomorphic to the Lie superalgebra `gThree` of the proofs over this field. -/
theorem isGThree_iff_isIsomorphic_gThree {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (g : LieSuperalgebraB K L) : g.IsGThree ↔ (gThree K).IsIsomorphic g :=
  ⟨(gThree_isGThree K).isIsomorphic, (gThree_isGThree K).of_isIsomorphic⟩

end Published2.Links.LieSuper

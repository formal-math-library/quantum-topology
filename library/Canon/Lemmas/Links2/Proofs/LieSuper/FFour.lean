/-
The Lie superalgebra F(4): the one of the proofs and the official notion.
-/
import Canon.Lemmas.LieSuper.FFour

/-!
# The Lie superalgebra `F(4)`

The proofs use the Lie superalgebra `LieSuperalgebraB.fFour` over a field of characteristic zero.
The official `LieSuperalgebraB.IsFFour` is a property of Lie superalgebras, and holds exactly for
those that are isomorphic to it.

## Main results

* `Published2.Links.LieSuper.isFFour_iff_isIsomorphic_fFour`
-/

namespace Published2.Links.LieSuper

open LieSuperalgebraB

/-- A Lie superalgebra over a field of characteristic zero is `F(4)` in the official sense if and
only if it is isomorphic to the Lie superalgebra `fFour` of the proofs. -/
theorem isFFour_iff_isIsomorphic_fFour {K L : Type*} [Field K] [CharZero K] [AddCommGroup L]
    [Module K L] (g : LieSuperalgebraB K L) : g.IsFFour ↔ (fFour K).IsIsomorphic g :=
  ⟨(fFour_isFFour K).isIsomorphic, (fFour_isFFour K).of_isIsomorphic⟩

end Published2.Links.LieSuper

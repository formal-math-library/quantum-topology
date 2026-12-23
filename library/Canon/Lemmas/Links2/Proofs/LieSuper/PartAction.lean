/-
The homogeneous parts of a Lie superalgebra as modules over the even part.
-/
import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.Published2.LieSuper.PartAction

/-!
# The homogeneous parts as modules over the even part

Over a field of characteristic zero the proofs on the Killing form of a Lie superalgebra take its
homogeneous parts as submodules for the Lie algebra of the even part.  The action on a submodule
is the official action of the even part on the homogeneous part.

## Main results

* `Published2.Links.LieSuper.conj_toEnd_partLieSubmodule`
-/

namespace Published2.Links.LieSuper

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  (g : LieSuperalgebraB K L) (i : ZMod 2)

/-- **The submodule of a homogeneous part carries the official action of the even part.** -/
theorem conj_toEnd_partLieSubmodule (a : g.part 0) :
    (LinearEquiv.ofEq _ _ (g.toSubmodule_partLieSubmodule i)).conj
        (LieModule.toEnd K (g.part 0) (g.partLieSubmodule i) a) =
      Published2.LieSuper.partAction g i a :=
  rfl

end Published2.Links.LieSuper

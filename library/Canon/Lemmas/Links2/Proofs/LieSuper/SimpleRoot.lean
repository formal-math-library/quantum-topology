/-
The simple roots of Chevalley generators of a Lie superalgebra, in the proofs and officially.
-/
import Canon.Lemmas.LieSuper.Kac.MetrizedIsomorphism
import Canon.Published2.LieSuper.Chevalley

/-!
# Simple roots of Lie superalgebras

The weight of the generator `e i` of Chevalley generators in the proofs is the official simple root
of the linearly independent elements `h k` and the Cartan matrix.
-/

namespace Published2.Links.LieSuper

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L] [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L}

/-- The weight of the generator `e i` in the proofs is the official simple root. -/
theorem root_eq_simpleRoot (d : g.CartanDatum ι) (i : ι) :
    d.root i = Published2.LieSuper.simpleRoot d.linearIndependent_h d.A i :=
  rfl

end Published2.Links.LieSuper

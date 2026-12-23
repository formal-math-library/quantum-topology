/-
The twist of the group algebra of the symmetric group on three letters, as a quasi-bialgebra.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Hopf.OrderTwoTwist

/-!
# A quasi-bialgebra that is not commutative

The twist of the group algebra `𝔽₅[S₃]` by an element of order two, as a term of
`QuasiBialgebra`.
-/

namespace Hopf.InvolutionTwist

/-- The group algebra `𝔽₅[S₃]`. -/
abbrev GroupAlg : Type := OrderTwoTwist.GroupAlg

/-- The transposition `σ = (0 1)` in the group algebra. -/
noncomputable def s : GroupAlg := MonoidAlgebra.of (ZMod 5) _ (Equiv.swap 0 1)

/-- The transposition `τ = (1 2)` in the group algebra. -/
noncomputable def t : GroupAlg := MonoidAlgebra.of (ZMod 5) _ (Equiv.swap 1 2)

/-- The twist of the group algebra by the element of order two. -/
noncomputable def twisted : QuasiBialgebra (ZMod 5) GroupAlg where
  comul := OrderTwoTwist.comul
  counit := OrderTwoTwist.counit
  associator := OrderTwoTwist.associator
  comul_associator := OrderTwoTwist.comul_associator
  pentagon := OrderTwoTwist.pentagon
  counit_comul := OrderTwoTwist.counit_comul
  comul_counit := OrderTwoTwist.comul_counit
  counit_associator := OrderTwoTwist.counit_associator

end Hopf.InvolutionTwist

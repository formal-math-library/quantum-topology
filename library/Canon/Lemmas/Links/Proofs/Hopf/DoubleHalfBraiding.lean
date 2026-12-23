/-
The half-braidings of the representations of the Drinfeld double.
-/
import Canon.Lemmas.Links.Proofs.DrinfeldDouble.RightHalfBraiding

/-!
# The half-braiding of a representation of the Drinfeld double

A representation `M` of the Drinfeld double `D(H)` gives a half-braiding on its restriction to `H`.
`Published.DrinfeldDouble.halfBraiding M` consists of the isomorphisms `X ⊗ M ≅ M ⊗ X`, which form
a half-braiding in the monoidal opposite, and `Hopf.DoubleCenter.halfBraiding M` of their inverses
`M ⊗ X ≅ X ⊗ M`. To invert is a bijection `CategoryTheory.HalfBraiding.toRight` between the two
kinds of half-braidings, with inverse `CategoryTheory.HalfBraiding.ofRight`, and it takes one to the
other. They are compared for `k` and `H` in the same universe, where both are defined.

## Main results

* `Published.Links.DoubleHalfBraiding.halfIso_eq`: the isomorphisms `X ⊗ M ≅ M ⊗ X` are equal.
* `Published.Links.DoubleHalfBraiding.halfBraiding_toRight`,
  `Published.Links.DoubleHalfBraiding.halfBraiding_ofRight`: the half-braidings agree.
-/

noncomputable section

namespace Published.Links.DoubleHalfBraiding

open CategoryTheory MonoidalCategory MonoidalOpposite
open Hopf (FDRep)

universe u

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  (M : FDRep k (Hopf.DrinfeldDouble k H))

/-- **Agreement of the half-braidings**: the inverses of `Hopf.DoubleCenter.halfBraiding M` are
`Published.DrinfeldDouble.halfBraiding M`. -/
theorem halfBraiding_toRight :
    (Hopf.DoubleCenter.halfBraiding M).toRight = Published.DrinfeldDouble.halfBraiding M :=
  RightHalfBraiding.rightHalfBraiding_eq M

/-- The inverses of `Published.DrinfeldDouble.halfBraiding M` are
`Hopf.DoubleCenter.halfBraiding M`. -/
theorem halfBraiding_ofRight :
    (Published.DrinfeldDouble.halfBraiding M).ofRight = Hopf.DoubleCenter.halfBraiding M := by
  rw [← halfBraiding_toRight]
  exact HalfBraiding.ofRight_toRight _

/-- The isomorphisms `Hopf.DoubleCenter.halfIso` and `Published.DrinfeldDouble.halfBraidingIso` from
`X ⊗ M` to `M ⊗ X` are equal. -/
theorem halfIso_eq (X : FDRep k H) :
    Hopf.DoubleCenter.halfIso M X = Published.DrinfeldDouble.halfBraidingIso M X :=
  congrArg (fun b : HalfBraiding (mop (Hopf.DoubleCenter.restrictObj M)) => (b.β (mop X)).unmop)
    (RightHalfBraiding.rightHalfBraiding_eq M)

end Published.Links.DoubleHalfBraiding

import Canon.Lemmas.LieSuper.GThree
import Canon.Published2.Octonion.GTwo

/-!
# The imaginary octonions and the Lie algebra `G₂`

The proofs build the exceptional Lie superalgebra `G(3)` from the Lie algebra `G₂`, its
representation on the imaginary octonions and the inner derivations. These are the official ones.

## Main results

* `Published2.Links.Octonion.octLeft_eq`: the matrices of the cross product.
* `Published2.Links.Octonion.gTwo_eq`: the Lie algebra `G₂`.
* `Published2.Links.Octonion.gTwoAct_eq`: its representation of dimension 7.
* `Published2.Links.Octonion.octDer_eq`, `gTwoPair_eq`: the inner derivations.
-/

namespace Published2.Links.Octonion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The matrix of the cross product with an imaginary octonion that the proofs use is the official
one. -/
theorem octLeft_eq (u : Fin 7 → K) :
    LieSuperalgebraB.octLeft u = Published2.Octonion.crossMatrix u :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Published2.Octonion.crossMatrix, Matrix.toLin'_toMatrix', Matrix.toLin'_apply,
      ← LieSuperalgebraB.octCross_eq]
    rfl

variable (K) in
/-- The Lie algebra `G₂` of the proofs is the official one, over every field. -/
theorem gTwo_eq : LieSuperalgebraB.gTwo K = Published2.Octonion.gTwo K :=
  rfl

/-- The representation of `G₂` on the imaginary octonions that the proofs use is the official
one. -/
theorem gTwoAct_eq (X : LieSuperalgebraB.gTwo K) :
    LieSuperalgebraB.gTwoAct K X = Published2.Octonion.gTwoRep K X :=
  rfl

/-- The matrix of the derivation `D(s, t)` that the proofs use is that of the official inner
derivation. -/
theorem octDer_eq (s t : Fin 7 → K) :
    LieSuperalgebraB.octDer s t = Published2.Octonion.innerDerivation K s t :=
  rfl

variable (K) in
/-- The pairing of two imaginary octonions with values in `G₂` that the proofs use is the official
inner derivation. -/
theorem gTwoPair_eq : LieSuperalgebraB.gTwoPair K = Published2.Octonion.innerDerivation K :=
  rfl

end Published2.Links.Octonion

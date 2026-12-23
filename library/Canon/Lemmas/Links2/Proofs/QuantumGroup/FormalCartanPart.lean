/-
The Cartan part of the R-matrix of the proofs in the square root of the variable.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRMatrix
import Canon.Bridge.Proofs.QuantumGroup.Formal.RMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedConjugation

/-!
# The Cartan part of the R-matrix in the square root of the variable

The proofs use the Cartan part `D` of the universal R-matrix as a unit of the completed tensor
square of the quantum group over series in `√h`.

## Main statements

* `Published2.Links.FormalUh.mapEquiv_diagonalPart`: over a field it is the official Cartan part of
  the quantum group over series in `√h`.
* `Published2.Links.FormalUh.map_diagonalPart`: over any commutative `ℚ`-algebra it comes from the
  official Cartan part over series in `h`, with `(√h) ^ 2` for `h`.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB UhSqrt)
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Cartan parts over series in `√h` agree. -/
theorem mapEquiv_diagonalPart (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] {C : CartanDatum I}
    (hC : C.IsFiniteType) :
    Units.mapEquiv (Bridge.UhFormal.square k C).toMulEquiv
        (UhB.diagonalPart k C (UhSqrt.parameter k) hC) =
      cartanUnit C.toOther (Bridge.UhFormal.scaling k C) :=
  Units.ext (Bridge.UhFormal.square_diagonalPart hC)

/-- The Cartan part over series in `√h` is the image of the official one over series in `h`. -/
theorem map_diagonalPart {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
    (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) :
    Units.map ((tensorToRoot C.toOther.a d 2).comp (square hd : _ →+* _)).toMonoidHom
        (UhB.diagonalPart k C (halfParameter k) hC) = cartanUnit C.toOther d := by
  refine Units.ext ?_
  change tensorToRoot C.toOther.a d 2 (square hd _) = _
  rw [square_diagonalPart hd hC, tensorToRoot_tensorMk]
  rfl

end Published2.Links.FormalUh

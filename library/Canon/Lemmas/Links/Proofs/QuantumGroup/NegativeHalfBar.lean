import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.Links.Proofs.QuantumGroup.BarField
import Canon.QuantumGroup.BarInvolution

/-!
# The bar involution of the negative half of a quantum group

The negative half `f` of the quantum group of a Cartan datum is defined twice in the library:
`Canon.NegativeHalf` is presented by the quantum Serre relations, and
`QuantumGroup.LusztigAlgebraB` is the quotient of the free algebra by the radical of Lusztig's form.
They are isomorphic by `QuantumGroup.LusztigAlgebraB.ofOther`, which keeps the generators `θ_i`.
Each has a bar involution, which fixes the `θ_i` and sends `q` to `q⁻¹`. The isomorphism carries the
one to the other.

## Main results

* `Published.Links.NegativeHalfBar.ofOther_bar`: the bar involutions correspond.
-/

namespace Published.Links.NegativeHalfBar

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- **The bar involution of `f`.** The isomorphism of the two forms of the negative half `f` of a
quantum group carries the bar involution `Canon.NegativeHalf.bar` to the bar involution
`QuantumGroup.LusztigAlgebraB.barInvolution`, for every Cartan datum. -/
theorem ofOther_bar (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.bar x) =
      LusztigAlgebraB.barInvolution C (LusztigAlgebraB.ofOther C x) := by
  change _ = LusztigAlgebraB.bar C (LusztigAlgebraB.ofOther C x)
  induction x using Canon.NegativeHalf.induction with
  | algebraMap r =>
    rw [Canon.NegativeHalf.bar_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes,
      LusztigAlgebraB.bar_algebraMap, BarField.barQ_apply]
  | theta i =>
    rw [Canon.NegativeHalf.bar_theta, LusztigAlgebraB.ofOther_theta, LusztigAlgebraB.bar_theta]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end Published.Links.NegativeHalfBar

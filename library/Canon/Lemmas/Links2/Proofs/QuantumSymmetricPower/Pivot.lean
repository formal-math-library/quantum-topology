/-
The matrix that closes a strand is that of the pivotal element.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightValue
import Canon.Lemmas.Links2.Proofs.QuantumSymmetricPower.Monomial
import Canon.Published2.QuantumSymmetricPower.Pivot

/-!
# The pivotal element on the quantum symmetric powers

## Main results

* `Published2.Links.SymmetricPower.closingMatrix_eq`: the matrix with which the proofs close a
  strand of a symmetrically coloured braid is the official pivotal element.
-/

open Homfly.SymColour QuantumGroup

namespace Published2.Links.SymmetricPower

/-- **The pivotal elements agree**: for all `m` and `n` and every parameter `s` for which the
representation exists, the matrix that closes a strand in the proofs is the matrix of the official
pivotal element in the basis of monomials. -/
theorem closingMatrix_eq {k : Type*} [Field k] (m n : ℕ) (s : kˣ)
    (hs : (s ^ (CartanDatum.typeA m).index) ^ 2 ≠ 1) :
    closingMatrix s m n = LinearMap.toMatrixAlgEquiv (monoBasis m n k)
      (Published2.QuantumSymmetricPower.pivot (s ^ (CartanDatum.typeA m).index) (m + 1) n hs) :=
  DFunLike.congr_fun (symRep_eq m n s hs) _

end Published2.Links.SymmetricPower

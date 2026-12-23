import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding
import Canon.Lemmas.Links2.Proofs.QuantumSymmetricPower.Monomial

/-!
# The braiding of the quantum symmetric powers

## Main results

* `Published2.Links.SymmetricPower.symBraiding_eq`
-/

open QuantumGroup CartanDatum Homfly.SymColour Published2.QuantumSymmetricPower

namespace Published2.Links.SymmetricPower

variable {k : Type*} [Field k] {m : ℕ}

/-- **The braiding of the monomial module is that of the quantum symmetric power**, in the basis of
monomials and for each word, if the parameter `s ^ D` of the quantum group is not `1` or `-1`. -/
theorem symBraiding_eq (n : ℕ) (s : kˣ) (hs : (s ^ (typeA m).index) ^ 2 ≠ 1) (w : List (Fin m)) :
    let ρ := (LinearMap.toMatrixAlgEquiv (monoBasis m n k) : _ →ₐ[k] _).comp
      (slRep (s ^ (typeA m).index) (m + 1) n hs)
    symBraiding n s w = braiding (typeA m) s ρ ρ w := by
  rw [symBraiding, symRep_eq m n s hs]

end Published2.Links.SymmetricPower

import Canon.Lemmas.Links.Hecke.SchurWeyl

/-!
# The Hecke algebra on tensors and on words

The tensor power `V^{⊗n}` of the space `V` with basis `e_0, …, e_{N-1}` has a basis of words in `N`
letters. Jimbo's action of the Hecke algebra is given on the tensor power,
`Published.Hecke.tensorRep`, and on the words, where the generators act by
`QuantumSchurWeyl.exchange`. The two actions agree.

## Main results

* `Published.Links.WordTensor.toWords_tensorRep_T`: the action of the generators.
-/

namespace Published.Links.WordTensor

open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumSchurWeyl

variable {K : Type*} [Field K] {N n : ℕ}

/-- **The two actions of the Hecke algebra agree.** In the basis of words, the generator `T i` acts
on the tensor power through `Published.Hecke.tensorRep` as the operator `QuantumSchurWeyl.exchange`
of the positions `i` and `i + 1`. -/
theorem toWords_tensorRep_T (q : Kˣ) (i : Fin (n - 1)) :
    toWords K N n (Hecke.tensorRep q N n (T _ _ i)) = exchange (q : K) (posL i) (posR i) := by
  rw [Hecke.tensorRep, lift_T, conj_adjacentOperator]

end Published.Links.WordTensor

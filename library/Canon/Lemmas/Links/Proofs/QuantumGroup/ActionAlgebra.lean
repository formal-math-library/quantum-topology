import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published.QuantumGroup.TensorSpace

/-!
# The algebra of operators of the quantum group on tensor space

The operators by which the quantum group `U_q(gl_N)` acts on the tensor power `V^{⊗n}` of its
vector representation form the algebra `Published.QuantumGroup.glActionAlgebra`. On the words of
length `n` in `N` letters, which are a basis of `V^{⊗n}`, the operators of the generators are given
by formulas, and `QuantumSchurWeyl.actionAlgebra` is the algebra that they generate. The formulas
contain only the positive powers of the generators `K_a`. Their inverses lie in the algebra because
`V^{⊗n}` has finite dimension.

## Main result

* `Published.Links.ActionAlgebra.actionAlgebra_eq`: the two algebras are the same.
-/

namespace Published.Links.ActionAlgebra

open QuantumSchurWeyl

/-- For every nonzero `q` with `q² ≠ 1`, `QuantumSchurWeyl.actionAlgebra q` is the algebra
`Published.QuantumGroup.glActionAlgebra` of the operators of the quantum group `U_q(gl_N)` on the
tensor power `V^{⊗n}`, written in the basis of words. -/
theorem actionAlgebra_eq {K : Type*} [Field K] (q : Kˣ) (N n : ℕ) (hq : q ^ 2 ≠ 1) :
    actionAlgebra (q : K) =
      (QuantumGroup.glActionAlgebra q N n hq).map (toWords K N n).toAlgHom :=
  (map_range_tensorPowerRep q hq).symm

end Published.Links.ActionAlgebra

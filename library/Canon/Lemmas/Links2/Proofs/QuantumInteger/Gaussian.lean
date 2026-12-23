/-
The unbalanced quantum integers of the finite quantum groups.
-/
import Canon.Models.QuantumSl2.QBinomial
import Canon.Skein.Quantum.Integer

/-!
# Unbalanced quantum integers

`UqSl2.Gaussian.qInt p m` is the sum `1 + p + ⋯ + p^(m-1)` in a field.  This is the official
quantum integer `quantumNat`, which is defined over every commutative semiring.
-/

namespace Published2.Links.QuantumInteger

/-- **Unbalanced quantum integers agree**, for every element `p` of a field and every `m`. -/
theorem gaussian_qInt_eq {k : Type*} [Field k] (p : k) (m : ℕ) :
    UqSl2.Gaussian.qInt p m = quantumNat p m :=
  rfl

end Published2.Links.QuantumInteger

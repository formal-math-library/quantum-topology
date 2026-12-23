/-
The weights of the handle slide are quantum integers.
-/
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.Other.Proofs.Lemmas.Skein.Slide.Absorption

/-!
# The weights of the handle slide

The proof of the handle slide weighs colours by `Canon.Skein.Slide.weight q n`, the value of the
`n`-th Chebyshev polynomial of the second kind at `q + q⁻¹`.  For every unit `q` of a commutative
ring and every `n` this is the official balanced quantum integer `[n + 1]` at `q`.
-/

namespace Published2.Links.QuantumInteger

/-- **The weight of the colour `n` is the quantum integer `[n + 1]`**, for every unit `q` of every
commutative ring. -/
theorem slideWeight_eq_qInt {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    Canon.Skein.Slide.weight q n = QuantumGroup.qInt q ((n : ℤ) + 1) :=
  TemperleyLiebB.eval_S_eq_qInt q n

end Published2.Links.QuantumInteger

import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorTrace
import Canon.Published3.Homfly.RankParameters

/-!
# The parameters of the framed Homfly skein for the vector module of type `A`

Some proofs write the parameters `x`, `v`, `s` of the framed Homfly skein that belong to the vector
module of the quantum group of type `A_n` as `QuantumInvariant.hX`, `QuantumInvariant.hV` and
`QuantumInvariant.hS`. They are the official parameters for `SU(n + 1)`.
-/

namespace Published3.Links.HomflyRankParameters

/-- **The parameters of the framed Homfly skein** for the vector module of type `A_n` are the
official ones for `SU(n + 1)`, over a field. -/
theorem homflyRankParameters_succ {K : Type*} [Field K] (t : Kˣ) (n : ℕ) :
    homflyRankParameters t (n + 1) = (QuantumInvariant.hX t, QuantumInvariant.hV t n,
      QuantumInvariant.hS t n) := by
  rw [homflyRankParameters, QuantumInvariant.hV, sq]

end Published3.Links.HomflyRankParameters

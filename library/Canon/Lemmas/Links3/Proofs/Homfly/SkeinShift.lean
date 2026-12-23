import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute
import Canon.Published3.Homfly.SkeinShift

/-!
# The skein algebra on neighbouring strands

Over a field, the copy of the HOMFLY skein algebra of braids on the strands from `o` on is given by
the inclusion `Published3.Homfly.skeinShift`.
-/

namespace Published3.Links.Homfly

/-- The two inclusions of skein algebras extend a braid by the same trivial strings. -/
theorem shiftAlg_eq_skeinShift {K : Type*} [Field K] (t x : K) {k N : ℕ} (o : ℕ) (h : o + k ≤ N) :
    Homfly.SkeinAlgebra.shiftAlg t x o h = Published3.Homfly.skeinShift t x o h :=
  rfl

end Published3.Links.Homfly

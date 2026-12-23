import Canon.Lemmas.Hecke.Bead.MarkovWeight
import Canon.Published.Hecke.WenzlParameter

/-!
# The weight of Wenzl's Markov trace at a root of unity

The weight `HeckeAlgebraB.Bead.weightEta l k` belongs to the parameter `exp (2 π i / l)` of the
Hecke algebras. It is Wenzl's weight for this parameter, the integer `k` and the level `l - k`.

## Main results

* `Published.Links.WenzlWeight.weightEta`: the two weights agree.
-/

namespace Published.Links.WenzlWeight

open HeckeAlgebraB

/-- **Wenzl's weight at a root of unity.**  The weight `HeckeAlgebraB.Bead.weightEta l k` is the
value of `Published.Hecke.wenzlWeight` at the root of unity `q = exp (2 π i / l)` and the integer
`k`. -/
theorem weightEta (l k : ℕ) [NeZero l] :
    Bead.weightEta l k =
      Published.Hecke.wenzlWeight (Complex.exp (2 * Real.pi * Complex.I / l)) k := by
  rw [← Bead.root_eq_exp]
  rfl

end Published.Links.WenzlWeight

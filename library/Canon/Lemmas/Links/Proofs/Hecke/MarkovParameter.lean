import Canon.Lemmas.Hecke.Bead.Trace
import Canon.Published.Hecke.WenzlParameter

/-!
# The parameter of the Markov trace on paths of bead configurations

The Markov trace that is built from paths of `k` beads on a circle with `l` places has the parameter
`HeckeAlgebraB.Bead.markovParam`. It is the parameter of Wenzl's Markov trace for the integer `k` at
`q = exp (2 π i / l)`.

## Main results

* `Published.Links.MarkovParameter.markovParam_eq`: the two parameters agree for `l ≥ 2`.
* `Published.Links.MarkovParameter.markovParam_one`: the two values for `l = 1`.
-/

namespace Published.Links.MarkovParameter

open HeckeAlgebraB

/-- **The parameter of the Markov trace.**  For `l ≥ 2` and every `k`, the parameter
`HeckeAlgebraB.Bead.markovParam l k` is the parameter `Published.Hecke.wenzlParameter` of Wenzl's
trace for the integer `k` at the root of unity `exp (2 π i / l)`. -/
theorem markovParam_eq {l : ℕ} [NeZero l] (hl : 2 ≤ l) (k : ℕ) :
    Bead.markovParam l k =
      Hecke.wenzlParameter (Complex.exp (2 * Real.pi * Complex.I / l)) k := by
  rw [← Bead.root_eq_exp, Hecke.wenzlParameter, Hecke.quantumInteger, if_neg (Bead.root_ne_one hl),
    zpow_natCast, div_div_eq_mul_div, Bead.markovParam]

/-- For `l = 1` the root of unity is `1`, where the fraction `q ^ k (q - 1) / (q ^ k - 1)` has no
meaning, and the two parameters differ: `HeckeAlgebraB.Bead.markovParam` is `0` and
`Published.Hecke.wenzlParameter` is the limit `1 / k`. -/
theorem markovParam_one (k : ℕ) :
    Bead.markovParam 1 k = 0 ∧ Hecke.wenzlParameter (1 : ℂ) k = 1 / k := by
  have h : Bead.root 1 = 1 := by
    rw [Bead.root_eq_exp, Nat.cast_one, div_one, Complex.exp_two_pi_mul_I]
  exact ⟨by rw [Bead.markovParam, h, sub_self, mul_zero, zero_div],
    by simp [Hecke.wenzlParameter, Hecke.quantumInteger]⟩

end Published.Links.MarkovParameter

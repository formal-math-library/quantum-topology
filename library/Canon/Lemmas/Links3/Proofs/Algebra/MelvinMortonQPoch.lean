import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.ColoredJones.FigureEightSum

/-!
# The q-Pochhammer symbol

The proofs on coloured Jones polynomials write the `q`-Pochhammer symbol `(z; q)_k` as
`MelvinMorton.qPoch q z k`, with the base `q` first. It is the official `Ring.qPochhammer z q k`.
-/

namespace Published3.Links

/-- **The q-Pochhammer symbol.** The two versions agree in every commutative ring; only the order of
the arguments differs. -/
theorem qPochhammer_agreement {R : Type*} [CommRing R] (q z : R) (k : ℕ) :
    MelvinMorton.qPoch q z k = Ring.qPochhammer z q k :=
  rfl

end Published3.Links

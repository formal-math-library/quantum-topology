import Canon.Lemmas.Knot.Filling.Cayley.Chart
import Canon.Published.Hyperbolic.SiegelHeight

/-!
# The height function of the Siegel domain in two complex dimensions

The Cayley map onto the ball of `ℂ²` starts from the Siegel domain in `ℂ × ℂ`, whose height function
is `Knot.halfspaceHeight`. It is the case of one coordinate of the height function
`Published.Hyperbolic.siegelHeight`.

## Main results

* `Published.Links.SiegelHeight.halfspaceHeight_eq`: the two functions are equal.
-/

namespace Published.Links.SiegelHeight

/-- **The height function of the Siegel domain.** On `ℂ × ℂ` the function `Knot.halfspaceHeight` is
the height function `Published.Hyperbolic.siegelHeight`. -/
theorem halfspaceHeight_eq : Knot.halfspaceHeight = Hyperbolic.siegelHeight := rfl

end Published.Links.SiegelHeight

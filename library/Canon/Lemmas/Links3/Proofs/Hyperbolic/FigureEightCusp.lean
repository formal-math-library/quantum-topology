import Canon.Published3.Hyperbolic.FigureEightHolonomy
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripCusp

/-!
# The cusp of the figure-eight knot complement

The translations at infinity used for the asymptotics of the surgeries on the figure-eight knot are
the official periods of the cusp.
-/

namespace Published3.Links.FigureEightCusp

/-- **The periods of the cusp** of the proofs are the official ones. -/
theorem cuspPeriods_eq : WRT.FigureEightAsymptotics.cuspPeriods = figureEightCuspPeriods :=
  rfl

end Published3.Links.FigureEightCusp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The standard flow of a handle

On a product `U × V` of real normed spaces, meant to be euclidean, the quadratic form
`‖y‖² - ‖x‖²` has the normalised gradient `(-x, y) / (2 (‖x‖² + ‖y‖²))`, along which it increases
at unit speed and `‖x‖ ‖y‖` is constant.  Its integral curves are written down explicitly.

## Main definitions

* `FurtherProofs.DInvariant.BordismPresentation.Handle.quad`,
  `FurtherProofs.DInvariant.BordismPresentation.Handle.sqNorm`: `‖y‖² - ‖x‖²` and `‖x‖² + ‖y‖²`.
  -/

open Set

noncomputable section

namespace FurtherProofs.DInvariant.BordismPresentation.Handle

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The quadratic form `‖y‖² - ‖x‖²` of a handle. -/
def quad (z : U × V) : ℝ :=
  ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2

/-- The square `‖x‖² + ‖y‖²` of the euclidean length of a point of a product. -/
def sqNorm (z : U × V) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

end FurtherProofs.DInvariant.BordismPresentation.Handle

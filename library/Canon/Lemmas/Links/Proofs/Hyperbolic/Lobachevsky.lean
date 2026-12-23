import Canon.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.Manifold.Hyperbolic.Lobachevsky

/-!
# The Lobachevsky function

`Hyperbolic.lobachevsky` and `Canon.lobachevsky` are the same function
`Λ(θ) = -∫₀^θ log |2 sin t| dt` of a real angle.

## Main result

* `Published.Links.Hyperbolic.lobachevsky_eq`: the two functions are equal.
-/

namespace Published.Links.Hyperbolic

/-- `Canon.lobachevsky` agrees with `Hyperbolic.lobachevsky`: they are the same function on the
real line. -/
theorem lobachevsky_eq : Canon.lobachevsky = _root_.Hyperbolic.lobachevsky :=
  rfl

end Published.Links.Hyperbolic

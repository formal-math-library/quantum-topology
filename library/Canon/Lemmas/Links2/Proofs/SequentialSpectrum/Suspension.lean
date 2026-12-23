/-
The suspension of a spectrum, written in the proofs as the smash product with the circle.
-/
import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Canon.CobordismProgram.SphereGamma.Proofs.Turn

/-!
# The suspension of a spectrum

The proofs of Segal's theorem on Γ-spaces smash a sequential spectrum with the circle, modelled as
the unit interval with its ends collapsed.  This is the suspension of the spectrum.

## Main results

* `Published2.Links.SequentialSpectrum.suspended_eq`: the smash product of a spectrum with the
  circle is its suspension.
* `Published2.Links.SequentialSpectrum.suspendedMk_eq`: the classes of points agree.
-/

open scoped unitInterval

namespace Published2.Links.SequentialSpectrum

open CobordismProgram.SphereGamma

variable (E : _root_.SequentialSpectrum.{0})

/-- For every sequential spectrum `E`, the spectrum `E ∧ S¹` of the proofs is the suspension of
`E`: both have the same spaces, base points and structure maps. -/
theorem suspended_eq : suspended E = E.suspension := rfl

/-- The class of a point of the `n`-th space and a point of the interval in the smash product of
the proofs is its class in the suspension. -/
theorem suspendedMk_eq (n : ℕ) (x : E.space n) (t : I) :
    suspendedMk E n x t = E.suspensionMk n (x, t) := rfl

end Published2.Links.SequentialSpectrum

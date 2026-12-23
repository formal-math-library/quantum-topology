/-
The charge of a connection on a four-manifold with torus ends, from its values there.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.EndValue
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Time
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw.Density
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume

/-!
# The charge on manifolds with torus ends

Let a connection on a framed four-manifold with ends `T³ × (0, ∞)` have no time component on the
ends and components `β` along the torus which do not depend on the time.  Then its charge is the
sum over the ends of the integrals of `⟨β₀, β₁ β₂⟩` over the torus.  For `β = u⁻¹ du` these are the
degrees of the maps `u`.
-/

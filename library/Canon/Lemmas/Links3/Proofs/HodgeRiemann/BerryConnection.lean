import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ConnectionForm
import Canon.Published3.Manifold.BerryConnection
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The connection form of the line of a vector

For a vector that depends on complex coordinates, `HodgeRiemann.connectionOneForm` is the connection
form of the line that it spans, divided by `i`.  It is the negative of the official Berry
connection.

## Main result

* `connectionOneForm_eq`: each form is the negative of the other.
-/

namespace Published3.Links.BerryConnection

open scoped Manifold

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The connection form** of the line of a vector is the negative of its Berry connection. -/
theorem connectionOneForm_eq (v : (Fin d → ℂ) → F) (z u : Fin d → ℂ) :
    HodgeRiemann.connectionOneForm v z u = -berryConnection 𝓘(ℝ, Fin d → ℂ) v z ![u] := by
  rw [berryConnection, mfderiv_eq_fderiv]
  exact ((congrArg Neg.neg (neg_mul _ _)).trans (neg_neg _)).symm

end Published3.Links.BerryConnection

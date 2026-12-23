/-
The virtual integral of the resolved conifold for every lift of the torus action.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Independence
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant

/-!
# Every lift of the torus action gives the same invariants

The virtual integral over the stable maps of positive degree to the resolved conifold is taken by
torus localisation, for a lift of the action on the line to the normal bundle.  It does not depend
on the lift.

## Main results

* `GromovWitten.AnyLift.virtualIntegral_eq_conifoldInvariant`
-/

open StatementNotions.GromovWitten

namespace GromovWitten.AnyLift

/-- **No lift of the torus action gives another value**: the virtual integral is the invariant, for
all weights `a` and `b` of the normal bundle. -/
theorem virtualIntegral_eq_conifoldInvariant (g : ℕ) {d : ℕ} (hd : 0 < d) {t : ℂ} (ht : t ≠ 0)
    (a b : ℂ) : virtualIntegral t g d a b = conifoldInvariant g d := by
  rw [virtualIntegral_eq_conifoldSum ht g hd, conifoldSum_eq_conifoldSum hasHodgeNumbers g hd ht,
    ← virtualIntegral_eq_conifoldSum ht g hd]
  exact StatementNotions.GromovWitten.virtualIntegral_eq_conifoldInvariant (hasHodgeNumbers g) hd
    (by ring)

end GromovWitten.AnyLift

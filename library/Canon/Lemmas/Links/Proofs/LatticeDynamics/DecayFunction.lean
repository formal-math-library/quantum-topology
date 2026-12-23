import Canon.Lemmas.LatticeDynamics.DecayingInteraction
import Canon.Published.LatticeDynamics.DecayFunction

/-!
# The decay function of Lieb–Robinson bounds: two definitions

`Published.LatticeDynamics.decayFunction` is a function of a real distance, with a real exponent.
`LatticeDynamics.decayWeight` is a function of two sites of a lattice, with a natural exponent. It
is the decay function of their distance.
-/

namespace Published.Links.LatticeDynamics

/-- For all sites `x` and `y` of a lattice, every rate `α` and every natural exponent `p`, the
weight `LatticeDynamics.decayWeight` is the value of `Published.LatticeDynamics.decayFunction` at
the distance of `x` and `y`. -/
theorem decayWeight_eq {V : Type*} (G : _root_.LatticeDynamics.SiteGeometry V) (α : ℝ) (p : ℕ)
    (x y : V) :
    _root_.LatticeDynamics.decayWeight G α p x y =
      Published.LatticeDynamics.decayFunction α p (G.dist x y) := by
  rw [_root_.LatticeDynamics.decayWeight, Published.LatticeDynamics.decayFunction, neg_mul,
    Real.rpow_natCast]

end Published.Links.LatticeDynamics

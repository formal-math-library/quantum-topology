import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Published2.Handlebody.Basic

/-!
# Handlebodies

The proofs and the published notion both call a space a handlebody of genus `g` when it is
homeomorphic to a standard one, a disc with `g` holes times an interval; the holes have different
sizes and positions.  The two standard handlebodies are homeomorphic, so the notions agree for every
genus and every space.

## Main results

* `Published2.Links.Handlebody.isHandlebody_iff`: the two notions agree.
-/

namespace Published2.Links.Handlebody

/-- **A space is a handlebody of genus `g` in the sense of the proofs exactly if it is a published
one.** -/
theorem isHandlebody_iff {g : ℕ} {X : Type*} [TopologicalSpace X] :
    Canon.IsHandlebody g X ↔ Published2.Handlebody.IsHandlebody g X :=
  Bridge.isHandlebody_iff_other

end Published2.Links.Handlebody

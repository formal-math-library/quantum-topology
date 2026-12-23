/-
The holonomy functor of the principal bundles over a connected space, as the official one.
-/
import Canon.Lemmas.FiniteGauge.ActionGroupoid
import Canon.Published2.FiniteGauge.HolonomyFunctor

/-!
# The holonomy functor over a connected space

Over a path-connected and locally path-connected space the library has a holonomy functor which
takes the holonomy of a principal bundle at a point that it chooses in the fibre over the base
point.  It is the official holonomy functor for these points.
-/

universe u v

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

/-- **The holonomy functors agree**: over a path-connected and locally path-connected space the
holonomy functor of the library is the official one for the points that it chooses in the fibres
over the base point, for every discrete group and every base point. -/
theorem holonomyFunctor_eq (Γ : Type v) [Group Γ] {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    PrincipalBundleB.holonomyFunctor Γ x =
      Published2.FiniteGauge.holonomyFunctor x fun P => (P.nonempty_fiber x).some :=
  rfl

end Published2.Links.FiniteGauge

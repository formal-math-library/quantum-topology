import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Published2.TangleExterior.TubeSide

/-!
# The sides of the tubes around a bottom-top tangle

The proof that the exterior of a bottom-top tangle is a manifold and the official notion mean the
same annuli by the sides of the tubes.
-/

namespace Published2.Links.TangleExterior

open FiniteTypeFoundations

/-- **The sides of the tubes agree** for every bottom-top tangle and each of its components. -/
theorem tubeSide_eq {g f : ℕ} (T : BottomTopTangle g f) (a : ArcIndex g f) :
    Published2.TangleExterior.tubeSide T a = T.tubeSide a :=
  rfl

end Published2.Links.TangleExterior

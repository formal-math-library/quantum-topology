/-
The standard pair of pants of the proofs and the official pair of pants.
-/
import Canon.Lemmas.Surface.PantsModel
import Canon.Published2.PlanarSurface

/-!
# The pair of pants

## Main result

* `Published2.Links.PlanarSurface.eSurface_eq`: the pair of pants of the proofs, with its
  orientation and its marked points, is the official one.
-/

namespace Published2.Links.PlanarSurface

/-- The pair of pants with the lowest point of each circle marked, as the proofs use it, is the
official pair of pants. -/
theorem eSurface_eq : Surface.PantsModel.eSurface = Published2.PlanarSurface.pairOfPants := rfl

end Published2.Links.PlanarSurface

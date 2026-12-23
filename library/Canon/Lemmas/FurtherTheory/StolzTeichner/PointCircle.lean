import Canon.FurtherTheory.StolzTeichner.Twist
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.Cylinder

/-!
# The circle over the point

## Main definitions

* `FurtherTheory.SuperCylinder.pointCircle`: the circle over the point, with its map to the point.
-/

open scoped Manifold

noncomputable section

namespace FurtherTheory.SuperCylinder

/-- The circle with the periodic spin structure over the point, with its map to the point. -/
def pointCircle : Collar.Over 𝓘(ℝ, Unit) Unit (CSManifold.superDomain 0 0 ⊤) :=
  ⟨circle ⊤ 0, .const _ _ ()⟩

end FurtherTheory.SuperCylinder

end

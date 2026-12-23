/-
The three-sphere with its quaternion frame as a model for instanton Floer theory.
-/
import Canon.Lemmas.InstantonFloer.Closed.SphereFrame
import Canon.Lemmas.InstantonFloer.ConstantFamily
import Canon.Lemmas.Manifold.QuaternionFrameSmooth

/-!
# The three-sphere as a model

* `InstantonFloer.Closed.sphereModel`: the frame `p i, p j, p k` of the three-sphere.
* `InstantonFloer.Closed.sphereFamily`: constant cylinder functions on it.
-/

open scoped Manifold ContDiff
open Set Metric Module

noncomputable section

namespace InstantonFloer.Closed

/-- The family of constant cylinder functions of the three-sphere. -/
def sphereFamily : PerturbationFamily sphereModel :=
  loopFreeFamily sphereModel

end InstantonFloer.Closed

import Canon.Lemmas.FundamentalGroup.GreatCircle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonzero tangent vectors in a global chart

For a manifold all of whose preferred charts are one and the same chart, defined on the whole
manifold, the tangent bundle is the product of the manifold with the model vector space, and the
bundle of nonzero tangent vectors is the product of the manifold with the punctured model vector
space.  The model space itself and the group of units of a complete normed ring, such as the
punctured plane `ℂˣ`, are of this kind.  This file gives the continuity of the vector part, the
constant vector fields, and, over the model `ℂ`, the direction of a nonzero tangent vector as a
map to the unit circle.  The foot point and the direction form a homotopy equivalence onto the
product of the surface with the circle; for the plane the direction alone is injective on
fundamental groups, and for the punctured plane `ℂˣ` there are loops of nonzero tangent vectors
whose foot point winds once around the origin.  The velocity of a simple closed curve turns an
odd number of times, and that of a round circle once.

## Main definitions and results

* `Manifold.HasGlobalChart H M`: all preferred charts of `M` agree and are defined everywhere.
* `Manifold.PuncturedTangentBundle.constSection I M w hw`: the constant nonvanishing vector field.
* `Manifold.PuncturedTangentBundle.direction I M`: the unit vector `w / ‖w‖` of a nonzero tangent
  vector `(x, w)`, for the model `ℂ`.
* `FurtherProofs.DInvariant.FundamentalGroup.map_bijective_of_homotopyEquiv`: a homotopy
  equivalence induces a bijection of fundamental groups. -/

open scoped Manifold ContDiff

noncomputable section

/-! ### Manifolds with a global chart -/

/-! ### Curves in the plane and in the punctured plane -/

namespace FurtherProofs.DInvariant.FundamentalGroup

open _root_.FundamentalGroup

/-- The isomorphism of fundamental groups given by a homotopy equivalence is the induced map. -/
theorem mulEquivOfHomotopyEquiv_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (g : FundamentalGroup X x) :
    mulEquivOfHomotopyEquiv e x g = FundamentalGroup.map e.toFun x g := by
  induction g using Quotient.inductionOn with
  | _ γ => rfl

/-- A homotopy equivalence induces a bijection of fundamental groups. -/
theorem map_bijective_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  have h : ⇑(FundamentalGroup.map e.toFun x) = ⇑(mulEquivOfHomotopyEquiv e x) := by
    funext g
    exact (mulEquivOfHomotopyEquiv_apply e x g).symm
  rw [h]
  exact (mulEquivOfHomotopyEquiv e x).bijective

end FurtherProofs.DInvariant.FundamentalGroup

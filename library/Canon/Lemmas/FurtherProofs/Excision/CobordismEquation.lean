/-
The equation and the almost complex structure of a cobordism over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsField

/-!
# The equation of a cobordism

The equation of a cobordism with data of singular instanton homology is a family with one parameter
over its orbifold with two ends.  On the ends its almost complex structure is given by the vector
fields of the data.

## Main definitions

* `FarTopology.Excision.CobordismData.IsEquation`: the equation over the orbifold.
* `FarTopology.Excision.CobordismData.sliceFields`: the vector fields at the two ends.

## Main result

* `FarTopology.Excision.CobordismData.hasFields`: the almost complex structure on the ends.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}

/-- The vector fields at the two ends. -/
def sliceFields : ∀ e, OrbifoldField (E.slices α β e).metric
  | .inl _ => a.field
  | .inr _ => b.field

/-- **The almost complex structure** is given by these vector fields on the ends. -/
theorem hasFields : (E.bifoldEnds hα hβ).HasFields E.complexField sliceFields
  | .inl _, i, t, ht, x, hx => E.hasField_left i t
    (show t < -1 by linarith [show 1 < -1 * t from ht]) x hx
  | .inr _, i, t, ht, x, hx => E.hasField_right i t
    (show 1 < t by linarith [show 1 < 1 * t from ht]) x hx

/-- The family `P`, which has one metric, is the equation of the cobordism over the orbifold. -/
structure IsEquation [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
    {S : ∀ e, SliceTerm (E.slices α β e).quaternions} {δ : ℝ}
    (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ) (P : Family m.bundle Unit) :
    Prop where
  metric_eq : P.metric () = 1
  isTermOf : m.IsTermOf (P.term ()) (E.endTerm α β)
  isCylindrical : P.IsCylindrical m.ends

end FarTopology.Excision.CobordismData

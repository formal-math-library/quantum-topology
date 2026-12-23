/-
Marked connections of an excision cobordism over its orbifold.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.FurtherProofs.Excision.CobordismEquation
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartOrientations

/-!
# Excision cobordisms as orbifolds with ends

The marked connections over the cobordism of an excision along tori are read as connections over an
orbifold with two ends, up to isomorphisms in the enlarged gauge group.  The equation of the
cobordism becomes a family with one parameter there, and its almost complex structure a self-dual
two-form, which orients the solutions.  The slices of the ends are divided into parts.

## Main definitions

* `FarTopology.Excision.CobordismData.IsReadAs`: marked connections over the orbifold.
* `FarTopology.Excision.CobordismData.IsFamilyOf`: the equation over the orbifold.
* `FarTopology.Excision.CobordismData.IsDivided`: the ends in parts.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} [LindelofSpace S.W] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}

/-- The terms of the slices at the two ends. -/
def sliceTerms (Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions)
    (Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions) :
    ∀ e, SliceTerm (E.slices α β e).quaternions
  | .inl _ => Q
  | .inr _ => Q'

/-- The automorphisms of the slices at the two ends which are gauge transformations off the tori. -/
def sliceGroups : ∀ e, Subgroup ((E.slices α β e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
  | .inl _ => (a.bundleSlice E.convex_left α).quaternions.innerOver {y | (y : X.Y) ∉ T.tori}
  | .inr _ =>
    (b.bundleSlice E.convex_right β).quaternions.innerOver {y | (y : X'.Y) ∉ T.symm.tori}

variable {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}

/-- The signs of the limits at the two ends. -/
def sliceSigns (D : ((a.bundleSlice E.convex_left α).datum Q).NormalSigns)
    (D' : ((b.bundleSlice E.convex_right β).datum Q').NormalSigns) :
    ∀ e, ((E.slices α β e).datum (sliceTerms Q Q' e)).NormalSigns
  | .inl _ => D
  | .inr _ => D'

/-- The classes of critical connections at the two ends. -/
def sliceClasses (x : Q.CriticalClass) (y : Q'.CriticalClass) :
    ∀ e, ((E.slices α β e).datum (sliceTerms Q Q' e)).CriticalClass
  | .inl _ => x
  | .inr _ => y

variable (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ)

/-- The marked connection `c₁` is the connection `A` over the orbifold, up to isomorphisms in the
enlarged gauge group. -/
def IsReadAs (c₁ : MarkedConnection E.atlas univ S.curve) (A : Bifold E.atlas → FormSpace) : Prop :=
  ∃ B : {B // c.bundle.IsConnection B}, m.read (B.1 - m.form) = A ∧
    ∃ τ, IsTwistedIso (dualClasses S.slices) c₁ (c.withForm B) τ

variable {ι κ : Type} (D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι)
  (D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ)

/-- The ends `V` are those of the model `m`, with the slices in parts. -/
structure IsDivided (V : m.bundle.Ends (Bordism.slice D.slice D'.slice) (Bordism.endSign ι κ)) :
    Prop where
  map_inl (i : ι) (p : ℝ × (D.slice i).Space) :
    (V.endAt (.inl i)).map p = (m.ends.endAt (.inl 0)).map (p.1, D.part i p.2)
  map_inr (k : κ) (p : ℝ × (D'.slice k).Space) :
    (V.endAt (.inr k)).map p = (m.ends.endAt (.inr 0)).map (p.1, D'.part k p.2)

attribute [local instance] borel

local instance : BorelSpace S.W := ⟨rfl⟩

/-- The family `P` is the equation of the cobordism over the orbifold, and `w` its almost complex
structure, to which the orientations `o` belong. -/
structure IsFamilyOf (w : m.bundle.TwoForm) (P : Family m.bundle Unit)
    (o : ∀ x, P.Signs (m.ends.withLimits x)) : Prop extends IsEquation m P where
  isFormOf : m.IsFormOf E.complexField sliceFields w
  isInvariant (x) : (o x).IsInvariant
  isOrientedBy : m.ends.IsOrientedBy (sliceSigns D.signs D'.signs) (fun _ => 0) w o

end FarTopology.Excision.CobordismData

end

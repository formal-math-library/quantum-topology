import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.FurtherNotions.SymmetricAlgebraScaling

/-!
# Conical closed subsets of the stack of singularities

The points of the stack of singularities of a prestack `Y` are glued from the singularities of the
affines smooth over `Y`.  So they form a space whose closed subsets are those that are closed on
every chart, and the multiplicative group acts on it chart by chart.

## Main definitions

* `FurtherNotions.conicalClosedSubsets Y`: the conical closed subsets.

## Main results

* `FurtherNotions.isConicalSupportCondition_iff`: the conical support conditions are the conical closed
  subsets.
* `FurtherNotions.exists_chartPoint_eq`: points are identified along every smooth map.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- The quotient topology: a subset is closed when it is closed on every chart. -/
instance : TopologicalSpace (Singularities Y) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- A subset is closed when it is closed on every chart. -/
theorem isClosed_iff {C : Set (Singularities Y)} :
    IsClosed C ↔ ∀ y, IsClosed (chartPoint y ⁻¹' C) :=
  (isQuotientMap_quot_mk (r := IsGlued Y)).isClosed_preimage.symm.trans isClosed_sigma_iff

variable (Y) in
/-- The conical closed subsets of the stack of singularities: the closed subsets stable under the
action of the multiplicative group, which scales the classes of degree two on every chart. -/
def conicalClosedSubsets : Set (Set (Singularities Y)) :=
  {C | IsClosed C ∧ ∀ y, IsScalingStable (chartPoint y ⁻¹' C)}

/-- **A support condition is conical exactly if it is a conical closed subset.** -/
theorem isConicalSupportCondition_iff {N : SupportCondition Y} :
    IsConicalSupportCondition Y N ↔ N.points ∈ conicalClosedSubsets Y :=
  ((forall_congr' fun _ => and_congr_right fun h => (isScalingStable_iff h).symm).trans
    forall_and).trans (and_congr_left' isClosed_iff).symm

/-- Along every smooth map of affines smooth over `Y` the gluing identifies points: the algebra map
that the relation asks for always exists. -/
theorem exists_chartPoint_eq {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y') :
    ∃ φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge ∧
        ∀ p q, DG.LiesOver φ q p → chartPoint y p = chartPoint y' q :=
  let ⟨φ, hφ⟩ := exists_algebraEdge_eq
    ((e.map (smoothPoints.algebra Y)).ofEq (algebraVertex_algebraOf _).symm
      (algebraVertex_algebraOf _).symm)
  ⟨φ, hφ, fun _ _ h => Quot.sound ⟨e, φ, hφ, h⟩⟩

end FurtherNotions

end

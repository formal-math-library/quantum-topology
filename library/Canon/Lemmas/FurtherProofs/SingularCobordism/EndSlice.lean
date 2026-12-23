/-
The slice of an end of a singular cobordism.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive

/-!
# The slice of an end

## Main definition

* `FurtherProofs.Orbifold.sliceDatum`: the three-sphere with a bundle and a perturbation.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open Metric (sphere)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The three-sphere with a bundle and a perturbation. -/
abbrev sliceDatum {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3}
    {F : QuaternionBundle T}
    (N : letI := borel (ConeSphere ζ); haveI : BorelSpace (ConeSphere ζ) := ⟨rfl⟩; SliceTerm F) :
    SliceDatum (𝓡 3) where
  Slice := ConeSphere ζ
  frame := T
  bundle := F
  term := N

end FurtherProofs.Orbifold

/-
Lemmas only: the tuples of a class on the interchanged diagram of a pair of systems.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.StageDual
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.ThinExit

/-!
# The tuples of a class on interchanged diagrams

The tuples of a `Spinᶜ` class of a pair of systems are a closed set of generators of the diagram
with the second system first, and a guard of the pair is a guard of loops there.

## Main results

* `FurtherProofs.ContactClass.preimage_spinTuples_dual`: the generators.
* `FurtherProofs.ContactClass.isClassClosed_spinTuples_dual`: they form a closed set.
* `FurtherProofs.ContactClass.hasLoopGuard_spinTuples_dual`: the guard of loops.
-/

open Set Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The tuples of a class as generators of the interchanged diagram. -/
theorem preimage_spinTuples_dual (g : A.IsSystemPair a b) :
    (Subtype.val ⁻¹' A.spinTuples s a b : Set (Duality.dual g.diagram).Generator) =
      dualSet g.diagram (g.stage.spinSet s) :=
  congrArg (dualSet g.diagram) (preimage_spinTuples_eq_spinSet g)

/-- The tuples of a class form a closed set of generators of the interchanged diagram. -/
theorem isClassClosed_spinTuples_dual [ConnectedSpace M.carrier] (hA : IsSide A.side)
    (g : A.IsSystemPair a b) :
    FlavourLevels.IsClassClosed (Duality.dual g.diagram) (Subtype.val ⁻¹' A.spinTuples s a b) := by
  rintro x y ⟨φ⟩
  rw [preimage_spinTuples_dual g]
  exact (Stage.isClassClosed_spinSet (A := g.stage) hA s (Duality.dualGenerator g.diagram y)
    (Duality.dualGenerator g.diagram x) ⟨Duality.classEquiv φ⟩).symm

/-- A guard of a pair is a guard of loops of the interchanged diagram. -/
theorem hasLoopGuard_spinTuples_dual {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
    {Q : Set A.diagram.Surface} (hA : IsSide A.side) (g : A.IsSystemPair a b)
    (hQ : IsGuard o f s A a b Q) : HasLoopGuard (Duality.dual g.diagram) (range A.diagram.w) Q
      (Subtype.val ⁻¹' A.spinTuples s a b) :=
  (preimage_spinTuples_dual g).symm ▸ (IsGuard.hasLoopGuard (A := g.stage) hQ hA).dual

end FurtherProofs.ContactClass

end

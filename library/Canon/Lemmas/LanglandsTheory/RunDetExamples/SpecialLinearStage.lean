import Canon.Lemmas.LanglandsTheory.RunDetExamples.SeriesRun
import Canon.Lemmas.LanglandsTheory.RunDetExamples.SpecialLinearChain

/-!
# The relative determinant of a step for `SL₂`

Let one step at a point of a curve glue two trivial `SL₂`-bundles by `diag(t, t⁻¹)`.  Then the
intersection of the two lattices of adjoint sections has codimension two in both, and the relative
determinant of the step has dimension one.

## Main results

* `LanglandsTheory.RunDetExamples.exists_commonLattice_runDet`
-/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement RelativeDet SatakeTheory

namespace LanglandsTheory.RunDetExamples

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  (x : testScheme (CommAlgCat.of k k) ⟶ X)
  [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]

/-- **The intersection of the two lattices has codimension two in both, and the relative determinant
of the step has dimension one.** -/
theorem exists_commonLattice_runDet :
    ∃ u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ,
      (∃ L : CommonLattice (sl2Chain u).algebra
          ((sl2Chain u).graphsUnionIdeal (chainRun x u).labels)
          ((sl2Chain u).agreeing (chainRun x u).agreesOff_before_after),
        L.pairs = (sl2Chain u).agreeing (chainRun x u).agreesOff_before_after ∧
          Module.finrank (sl2Chain u).algebra (_ ⧸ L.left) = 2 ∧
          Module.finrank (sl2Chain u).algebra (_ ⧸ L.right) = 2) ∧
        Module.finrank (sl2Chain u).algebra ((sl2Chain u).RunDet (chainRun x u)) = 1 :=
  (exists_loop_agreeing x).elim fun u hu => hu.elim fun φ hφ =>
    ⟨u, exists_commonLattice_and_finrank_runDet (A := sl2Chain u) (Field.toIsField k)
      (D := chainRun x u) labels_stepRun φ hφ.1 hφ.2.1
      (stepBasis u Set.univ (chainRun x u).before) (stepBasis u Set.univ (chainRun x u).after)
      (hφ.2.2 inputs_stepRun.1 inputs_stepRun.2)⟩

end LanglandsTheory.RunDetExamples

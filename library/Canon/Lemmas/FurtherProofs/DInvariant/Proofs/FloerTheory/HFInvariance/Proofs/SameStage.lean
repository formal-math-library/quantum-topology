import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.StageEnds

/-!
# Two diagrams over one stage

A diagram with analytic data over a stage is matched with the stage, in both orders.  So two
diagrams over one stage have matched homologies in every flavour that both admit (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 6.1 and
p.40).

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.haveMatchedHomologies_of_sameStage`: the matching.
-/

open scoped Manifold ContDiff

open Set Function FloerAnalysis FloerAnalysis.MOV FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {A : Stage M}
  {X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}

/-- **Two diagrams over one stage are matched** in every flavour for which both are admissible. -/
theorem haveMatchedHomologies_of_sameStage
    (hXf : X.IsAdmissibleFor f s) (hYf : Y.IsAdmissibleFor f s) (hX : IsDiagramOverStage X A)
    (hY : IsDiagramOverStage Y A) : HaveMatchedHomologies X Y f s := by
  have hdX : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  have hdY : 0 < Y.genus + 1 - 1 := by have := hY.genus_pos; omega
  obtain ⟨hXA, -, hXA₂, hne⟩ := FloerTheory.signedMatched_stageEnds (s := s) hXf hX hdX
  obtain ⟨-, hAY, hYA₂, -⟩ := FloerTheory.signedMatched_stageEnds (s := s) hYf hY hdY
  have hρ := isCountRelation_levelIso f
  have hk : 0 < A.diagram.k := A.k_eq_one ▸ one_pos
  exact FloerTheory.ModTwo.haveMatchedHomologies_of_signedMatched_of_areLevelEquivalentOn hXf hYf
    (hXA.trans hAY hk fun hP _ => hne hP) (hXA₂.trans hρ hk (hYA₂.symm hρ))

end FurtherProofs.DInvariant.HeegaardFloer

end

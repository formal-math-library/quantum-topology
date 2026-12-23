import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.BendMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.StageEnds

/-!
# Diagrams over the stages of a bend

The stages of a bend between strongly admissible ones are matched over the integers and each is
matched with a diagram over it, so the diagrams have matched systems of orientations with
isomorphic homologies in both orders (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorems 10.1 and 10.2).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.haveMatchedHomologies_of_isBendStep`: the case
  of a stabilisation of
  `FurtherProofs.DInvariant.HeegaardFloer.haveMatchedHomologies_of_isStageStep`. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.MOV FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.HFInvariance

open FurtherProofs.DInvariant

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **Diagrams over the two stages of a bend have matched homologies**, in both orders. -/
theorem haveMatchedHomologies_of_isBendStep
    (X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation))
    (A B : Stage M) (hf : X.IsAdmissibleFor f s) (hf' : Y.IsAdmissibleFor f s)
    (hX : IsDiagramOverStage X A) (hY : IsDiagramOverStage Y B) (hAB : Stage.IsBendStep A B)
    (hA : A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hB : B.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s) :
    HaveMatchedHomologies X Y f s ∧ HaveMatchedHomologies Y X f s := by
  have hdX : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  have hdY : 0 < Y.genus + 1 - 1 := by have := hY.genus_pos; omega
  obtain ⟨hAs, -⟩ := hX.areLevelEquivalentOn hA hdX
  obtain ⟨hBs, -⟩ := hY.areLevelEquivalentOn hB hdY
  obtain ⟨hXA, hAX, -, hneA⟩ := signedMatched_stageEnds (s := s) hf hX hdX
  obtain ⟨hYB, hBY, -, hneB⟩ := signedMatched_stageEnds (s := s) hf' hY hdY
  obtain ⟨hA₂, hB₂⟩ := signedMatched_of_isBendStep hAB hA hB hAs hBs f
  obtain ⟨h₁, h₂⟩ := holdsForGenericPath_homology_equiv_of_isBendStep hX hY hA hB hAB f
  have hkA : 0 < (stagePlaced A s).diagram.k := A.k_eq_one.symm ▸ one_pos
  have hkB : 0 < (stagePlaced B s).diagram.k := B.k_eq_one.symm ▸ one_pos
  constructor
  · exact haveMatchedHomologies_of_signedMatched hf hf'
      ((hXA.trans hA₂ hkA fun h _ => hneA h).trans hBY hkB fun _ h => hneB h) h₁
  · exact haveMatchedHomologies_of_signedMatched hf' hf
      ((hYB.trans hB₂ hkB fun h _ => hneB h).trans hAX hkA fun _ h => hneA h) h₂

end FurtherProofs.DInvariant.FloerTheory.HFInvariance

end

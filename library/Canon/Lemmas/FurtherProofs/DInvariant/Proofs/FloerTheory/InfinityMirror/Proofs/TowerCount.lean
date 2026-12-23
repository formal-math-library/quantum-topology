import Canon.Lemmas.FloerTheory.InfinityMirror.Reversed
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.RankBridge

/-!
# The number of towers of the reversed manifold

A diagram of a rational homology sphere and the diagram of the reversed manifold on the same
surface have, at a path and its reversal, folded homology of one dimension, and this is the number
of towers of each manifold.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityMirror.towerCount_neg`
-/

open scoped Manifold ContDiff

open Set Module HeegaardFloer HeegaardFloer.Reversal FloerAnalysis FloerAnalysis.GradedTower
  FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityMirror

open _root_.FloerTheory.InfinityMirror

/-- **The number of towers does not see the orientation.** -/
theorem towerCount_neg (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    LargeSurgery.towerCount { carrier := M.carrier, orientation := -M.orientation } =
      LargeSurgery.towerCount M := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram M.orientation hM
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have h := LargeSurgery.holdsForGenericPath_towerCount_eq_folded hM D hg
  have h' := LargeSurgery.holdsForGenericPath_towerCount_eq_folded hM (reversedDiagram D) hg
  have pair : ∀ {P : D.StructurePath → Prop} {P' : (reversedDiagram D).StructurePath → Prop},
      D.HoldsForGenericPath P → (reversedDiagram D).HoldsForGenericPath P' →
        ∃ J, P J ∧ P' (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) :=
    fun {P P'} hP hP' => by
    obtain ⟨J', hJ', J, rfl, hJ⟩ := exists_path (reversedDiagram D)
      (holdsForGenericPath_and (reversedDiagram D) hP'
        (holdsForGenericPath_reversed D (P' := fun J' => ∃ J,
          J' = Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J ∧ P J)
          (fun J hJ => ⟨J, rfl, hJ⟩) hP))
    exact ⟨J, hJ, hJ'⟩
  obtain ⟨J, hJ, hJ'⟩ := pair h h'
  obtain ⟨hr, hk⟩ := finrank_folded_reversed D J univ
  exact add_right_cancel (((congrArg (fun t : ℕ => LargeSurgery.towerCount
    { carrier := M.carrier, orientation := -M.orientation } + (t : ℤ)) hr).symm.trans hJ'.2).trans
      ((congrArg (Nat.cast : ℕ → ℤ) hk).trans hJ.2.symm))

end FurtherProofs.DInvariant.FloerTheory.InfinityMirror

end

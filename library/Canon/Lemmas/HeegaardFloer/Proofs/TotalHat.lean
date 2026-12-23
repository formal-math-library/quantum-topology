/-
The total hat homology of a closed three-manifold does not depend on the diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.TotalHat

/-!
# Invariance of the total hat homology

All admissible diagrams of a closed connected oriented three-manifold have the same homology of
holomorphic disks, for generic paths of almost complex structures.  So the total hat homology of the
manifold exists and is unique up to isomorphism.

## Main result

* `HeegaardFloer.exists_isTotalHatHomology_iff`
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace HeegaardFloer

/-- **The total hat homology exists and is unique up to isomorphism**: every admissible diagram of
the manifold computes it, for a generic path. -/
theorem exists_isTotalHatHomology_iff {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ V : ModuleCat.{0} (ZMod 2),
      (∀ W : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o W ↔ Nonempty (W ≃ₗ[ZMod 2] V)) ∧
      ∀ D : AnalyticDiagram o, D.IsAdmissible → D.HoldsForGenericPath fun J =>
        Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper)
          (fun _ : Fin 1 => D.basepoint) J ≃ₗ[ZMod 2] V) := by
  obtain ⟨V, hV, ⟨D, hD, U, hU, hj, G, hG, hd, h⟩, hu⟩ :=
    FlavourLevels.exists_isTotalHatHomology BDC.moveInputs o
  exact ⟨V, fun W => ⟨hu W, fun ⟨e⟩ => ⟨D, hD, U, hU, hj, G, hG, hd, fun J hJ =>
    (h J hJ).map (·.trans e.symm)⟩⟩, FlavourLevels.holdsForGenericPath_totalHat BDC.moveInputs hV⟩

end HeegaardFloer

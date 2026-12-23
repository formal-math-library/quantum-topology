/-
The theorem on extra pairs of basepoints from isotopies and handleslides.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedKnotSides
import Canon.Lemmas.FloerAnalysis.BP.Proofs.DiagramsArcPlaced
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SplitsPair
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfSteps
import Canon.Lemmas.FloerAnalysis.INV.Proofs.MoveInputs

/-!
# Extra pairs of basepoints, from isotopies and handleslides

The counts in nice diagrams, the connectedness of doubly pointed diagrams, stabilisations (from
handleslides), independence of the complex structure, arc placed diagrams, their knot sides for one
basepoint, the doubling of nice diagrams and the splitting of a pair are theorems.  So the theorem
on extra pairs of basepoints follows from invariance under isotopies and handleslides.

## Main result

* `FloerAnalysis.BP.exists_equivalent_tensor_vPower_of_moves`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open GridConcordance

/-- The counts in nice diagrams, as the induction on pairs of basepoints takes them. -/
theorem countsAsNice_proved (E : PointedDiagram) (hE : IsNiceForW E) (A : AnalyticData E) :
    A.HoldsForGenericPath (CountsAsNice E) :=
  countsAsNice_of_counts (fun D A => counts_in_nice_diagrams_polygonDomain D A) E hE A

/-- Doubly pointed diagrams of a knot in the three-sphere are joined by admissible moves. -/
theorem knotsConnected_proved : KnotsConnected := by
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact knotsConnected_of_moves_connect
    fun K hK => (moves_connect_pointed_diagrams_proved (Manifold.sphereOrientation 3)).1 K hK

/-- **Adding pairs of basepoints, from isotopies and handleslides.** -/
theorem exists_equivalent_tensor_vPower_of_moves
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hslide : Stab.HasHandleslideInvariance)
    (K : Knot.Link (𝓡 3) ThreeSphere 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (data : AnalyticData D)
    (D' : PointedDiagram) (hk' : D'.k = 1) (z' : Fin D'.k → D'.Surface)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (data' : AnalyticData D') :
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ m a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) m a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e) :=
  exists_equivalent_tensor_vPower_of_inputs (INV.moveInputs_of_isotopy_of_handleslide hiso hslide)
    knotsConnected_proved countsAsNice_proved
    (fun D Z hZ hl hu hk m _ _ hu' hv' huv hum hvm =>
      exists_stabilisation_splitsPair D Z hZ hl hu hk m hu' hv' huv hum hvm)
    diagramsArcPlaced arcPlacedKnotSides K D z hK data D' hk' z' hK' hD' data'

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end

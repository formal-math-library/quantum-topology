import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MovesConnectDiagrams.Proofs

/-!
# The total hat group

Given the invariance of the hat complex along single moves, some vector space is the total hat
group of a closed connected oriented three-manifold, every admissible diagram with analytic data,
of any genus, computes it, and it is unique up to isomorphism.  Moves connect the diagrams by the
theorem on pointed diagrams.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels.exists_isTotalHatHomology`: the group
  exists, is the homology of every diagram with one basepoint, and is unique. -/

open Set HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The homology of the diagrams with one basepoint is that of every admissible diagram with
analytic data. -/
theorem holdsForGenericPath_totalHat (I : BP.MoveInputs) {o : Manifold.Orientation (𝓡 3) M}
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : ∀ g, INV.IsHomologyOfDiagrams o g 1 V) (E : AnalyticDiagram o) (hE : E.IsAdmissible) :
    E.HoldsForGenericPath fun J => Nonempty (hatFloerHomology (range ∘ E.lower) (range ∘ E.upper)
      (fun _ : Fin 1 => E.basepoint) J ≃ₗ[ZMod 2] V) := by
  have h := (INV.holdsForGenericPath_onePointed I hV E.isDiagram
    (fun _ => by rwa [range_const]) (w' := fun _ => E.basepoint) (fun _ => rfl)
    (a := E.lower) (b := E.upper) fun _ _ => ⟨rfl, rfl⟩).2 E.marked E.nearDiagonal E.metric
    E.exists_isNearlySymmetric E.meetsEveryRegion E.disjoint_closure
  refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
  rw [inter_univ]
  exact h

/-- **The total hat group exists and is unique**: it is the homology of the diagrams with one
basepoint, and any other module with this property is isomorphic to it. -/
theorem exists_isTotalHatHomology (I : BP.MoveInputs) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ V : ModuleCat.{0} (ZMod 2), (∀ g, INV.IsHomologyOfDiagrams o g 1 V) ∧
      IsTotalHatHomology o V ∧
      ∀ W : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o W → Nonempty (W ≃ₗ[ZMod 2] V) := by
  obtain ⟨V, _, _, hV⟩ := INV.exists_isHomologyOfDiagrams (o := o) I
    (moves_connect_pointed_diagrams_proved o).2.2
  obtain ⟨E, hE⟩ := Diag.exists_analyticDiagram_isAdmissible o
  refine ⟨ModuleCat.of (ZMod 2) V, hV, ⟨E, hE, holdsForGenericPath_totalHat I hV E hE⟩,
    fun W hW => ?_⟩
  obtain ⟨D, hD, hP⟩ := hW
  obtain ⟨J, ⟨e⟩, ⟨f⟩⟩ := exists_path_and D hP (holdsForGenericPath_totalHat I hV D hD)
  exact ⟨e.symm.trans f⟩

end FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

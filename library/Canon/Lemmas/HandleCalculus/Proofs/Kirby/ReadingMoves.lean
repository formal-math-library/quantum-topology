/-
Readings carried along isotopies of tubes and flows.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Reading
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Ambient
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Isotopy

/-!
# Readings follow the moves which keep the handles

A diagram read on a node is read on every node got from it by an isotopy of the tubes or by a
flow.

## Main results

* `HandleCalculus.IsReading.of_isTubeIsotopy`: isotopies of the tubes.
* `HandleCalculus.IsReading.of_isAmbient`: flows.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M}
  {N N' : Cerf.Node M} {D : KirbyDiagram}

/-- A diagram read on a node is read on a node with isotopic tubes. -/
theorem IsReading.of_isTubeIsotopy (h : IsReading N o D) (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hI : N.IsTubeIsotopy N') : IsReading N' o D := by
  obtain ⟨Y, j, T, F, G, e, hFG, b, q, hj, hT, hp, hrest⟩ := h
  obtain ⟨T', e', hj', hT', hp'⟩ := hp.exists_of_isTubeIsotopy hN hN' hj hT hI
  exact ⟨Y, j, T', F, G, e', hFG, b, q, hj', hT', hp', hrest⟩

/-- A diagram read on a node is read on a node to which a flow carries it. -/
theorem IsReading.of_isAmbient (h : IsReading N o D) (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hA : N.IsAmbient N') : IsReading N' o D := by
  obtain ⟨Y, j, T, F, G, e, hFG, b, q, hj, hT, hp, hrest⟩ := h
  obtain ⟨j', T', e', hj', hT', hp'⟩ := hp.exists_of_isAmbient hN hN' hj hT hA
  exact ⟨Y, j', T', F, G, e', hFG, b, q, hj', hT', hp', hrest⟩

end HandleCalculus

end

/-
Smooth surgery along framed solid tori is topological regluing.
-/
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries

/-!
# Smooth surgery is topological regluing

The maps that present a smooth surgery along framed solid tori present a topological regluing, by
invariance of domain.

## Main results

* `FurtherTheorems.HomologySphereFiltration.isTopologicalRegluing_of_isFramedSurgery`.
-/

open Set Metric Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

namespace FurtherTheorems.HomologySphereFiltration

/-- **The tubes of a smooth surgery present a topological regluing.** -/
theorem isTopologicalRegluing_of_isFramedSurgery {M M' : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'} {ι : Type}
    {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'} (h : IsFramedSurgery o κ o' f ν) :
    IsTopologicalRegluing κ f ν := by
  obtain ⟨hκ, hf, hfi, -, hνs, -, hνi, hcore, hcov, hglue⟩ := h
  have hM : ∀ q : M', ∃ ψ : OpenPartialHomeomorph M' (EuclideanHalfSpace 3), q ∈ ψ.source :=
    fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩
  have hC : IsOpen (GraphClasper.tubeCores κ)ᶜ :=
    (isCompact_tubeCores_of_isFramedTubes hκ).isClosed.isOpen_compl
  refine ⟨.of_continuous_injective_isOpenMap hf.continuousOn.domRestrict
    (injOn_iff_injective.1 hfi) (Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) rfl
      continuous_subtype_val Subtype.val_injective (fun p => ?_) hM hf.continuousOn.domRestrict
      (injOn_iff_injective.1 hfi)),
    isOpenSolidTori_of_injective hM (fun x => (hνs x).continuousOn) hνi, hcore, hcov, hglue⟩
  have : Nonempty ↥(GraphClasper.tubeCores κ)ᶜ := ⟨p⟩
  exact ⟨(hC.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans (chartAt _ p.1), by simp⟩

end FurtherTheorems.HomologySphereFiltration

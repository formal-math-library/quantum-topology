/-
Lifts on closed surfaces.
-/
import Canon.DefectTQFT.AGS.MappingClassAction

/-!
# Lifts on closed surfaces

## Main results

* `DefectTQFT.AGS.isCiliumFilled_of_compact`: the plaquette of the cilium is filled.
* `DefectTQFT.AGS.isLift_zero_iff`: lifts without marked points are lifts along the map.
-/

open scoped Manifold ContDiff
open Set FundamentalGroup

namespace DefectTQFT.AGS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}

/-- **On a closed surface every plaquette of a fat graph is filled**, that of the cilium too. -/
theorem isCiliumFilled_of_compact [CompactSpace S] {n : ℕ} {P : GluingPattern n}
    (e : FatGraph P o) : IsCiliumFilled e := by
  intro x _ hx
  have hc : IsCompact (range e.toMap)ᶜ :=
    e.isFatGraphEmbedding.1.isOpen_range.isClosed_compl.isCompact
  rw [connectedComponentIn_eq_image hx]
  have : CompactSpace ↥(range e.toMap)ᶜ := isCompact_iff_compactSpace.1 hc
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- Without marked points the lifts of a diffeomorphism for a fat graph are those along its map. -/
theorem isLift_zero_iff [CompactSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) (f : Surface.diffeoGroup o (∅ : Set S))
    (ρ : MulAut (FreeGroup (Fin (2 * g)))) :
    IsLift g 0 e f ρ ↔ IsLiftAlong g e.toMap (f : S ≃ₜ S) ρ :=
  ⟨fun h => ⟨h.2.2.1.1, h.2.2.2⟩,
    fun h => ⟨hS, isCiliumFilled_of_compact e, ⟨h.1, 1, fun j => j.elim0⟩, h.2⟩⟩

end DefectTQFT.AGS

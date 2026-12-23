/-
The groups of links are graded modulo four.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Grading
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkGroups
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes

/-!
# Degrees in the groups of links

## Main result

* `FurtherProofs.Orbifold.Ground.isGrading_linkGroups`: the groups of links are graded.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.Orbifold.Ground

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {G : Ground Y}
  {O U L₀ : Set Y} {σ : Set Y → G.LinkSlice FloerSlice}

/-- **The groups of links are graded** modulo four. -/
theorem isGrading_linkGroups (hO : IsOpen O) (hGO : closure G.region ⊆ O) (hOU : O ⊆ U)
    (hL₀ : ∀ y ∈ O, y ∈ L₀ ↔ y ∈ G.link.zeros)
    (hσ : ∀ L, SingularCube.IsLink U L₀ L → (σ L).link.zeros = L)
    {δ : ∀ L, (σ L).slice.Generator → ZMod 4}
    (hδ : ∀ L, (σ L).slice.datum.IsIndexDegree (δ L)) :
    (linkGroups hO hGO hOU hL₀ σ hσ).IsGrading fun L => (σ L).slice.part (δ L) where
  disjoint := FloerSlice.disjoint_part (hδ _)
  iSup_eq_top L := FloerSlice.iSup_part (hδ L)
  exists_apply_mem {_ _ _ L L' _} := fun ⟨_, _, _, hm⟩ => hm.exists_apply_mem_part (hδ L) (hδ L')

end FurtherProofs.Orbifold.Ground

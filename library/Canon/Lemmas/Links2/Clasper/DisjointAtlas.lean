/-
Graph claspers with disjoint surfaces have atlases that cover disjoint neighbourhoods.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Clasper.ClasperSum

/-!
# Disjoint graph claspers

The surface of a graph clasper is compact, and its star charts can be squeezed into every
neighbourhood of it.  In a Hausdorff manifold two graph claspers with disjoint surfaces therefore
have star charts, and solid tori around their framed links, in disjoint neighbourhoods.

## Main results

* `Published2.GraphClasper.exists_isSurgeryTube_subset`: solid tori near the surface.
* `Published2.GraphClasper.exists_isSurgeryTube_disjoint`: solid tori in disjoint neighbourhoods.
-/

open Clasper Set
open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The surface of a graph clasper is compact. -/
theorem isCompact_carrier (G : Clasper.GraphClasper o γ) : IsCompact G.carrier := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hc : G.carrier = ⋃ c, χ c '' stdStar c := h.iUnion_image_stdStar.symm
  rw [hc]
  exact isCompact_iUnion fun c => (isCompact_stdStar c).image_of_continuousOn
    ((h.1 c).continuousOn.mono (stdStar_subset_chartDomain c))

/-- Every open set that contains the surface of a graph clasper contains a neighbourhood covered by
star charts, with solid tori around the framed link. -/
theorem exists_isSurgeryTube_subset (G : Clasper.GraphClasper o γ) {U : Set M} (hU : IsOpen U)
    (hG : G.carrier ⊆ U) :
    ∃ (N : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M), G.IsSurgeryTube N κ ∧ N ⊆ U := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  obtain ⟨χ', h', hχ'⟩ := h.exists_isAtlas_subset hU hG
  refine ⟨_, fun y p => χ' (endConstituent (ends.symm y)) (slotRot (endSlot (ends.symm y)) (stdTube p)),
    ⟨ends, twist, χ', h', rfl, fun x t w _ => ?_⟩, iUnion_subset fun c =>
      (hχ' c).trans inter_subset_left⟩
  simp only [Equiv.symm_apply_apply]

/-- Two graph claspers with disjoint surfaces in a Hausdorff manifold have solid tori around their
framed links in disjoint neighbourhoods. -/
theorem exists_isSurgeryTube_disjoint [T2Space M] {G₁ G₂ : Clasper.GraphClasper o γ}
    (h : Disjoint G₁.carrier G₂.carrier) :
    ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
      (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
      G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂ := by
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_carrier G₁) (isCompact_carrier G₂) h
  obtain ⟨N₁, κ₁, hκ₁, hN₁⟩ := exists_isSurgeryTube_subset G₁ hU₁ h₁
  obtain ⟨N₂, κ₂, hκ₂, hN₂⟩ := exists_isSurgeryTube_subset G₂ hU₂ h₂
  exact ⟨N₁, κ₁, N₂, κ₂, hκ₁, hκ₂, hd.mono hN₁ hN₂⟩

end Published2.GraphClasper

/-
Slides of diagrams read on two nodes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideDotted
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideFramed
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideModel

/-!
# Slides of diagrams and levels

A slide of diagrams is an exchange of two models in space.  Over a dotted circle it keeps the
handles of a node up to isotopies and parameters, and of a framed circle over a framed circle it
is one slide of tubes.  So the levels of nodes on which the two diagrams are read correspond up
to one slide.

## Main results

* `HandleCalculus.areSlideRelated_of_isSlide`
-/

noncomputable section

open scoped Manifold ContDiff

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {N' : Cerf.Node M'} {D D' : KirbyDiagram}

/-- **A slide of diagrams read on two nodes** relates their levels by at most one slide. -/
theorem areSlideRelated_of_isSlide (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hD : IsReading N o D) (hD' : IsReading N' o' D') (h : D.IsSlide D') :
    AreSlideRelated N o N' o' := by
  obtain ⟨e, i, a, G, W, W', q, E, σ, -, hde, hia, hex, hm, hm'⟩ := h.exists_exchange_models
  by_cases ha : a ∈ D.dotted
  · obtain ⟨X, hX, hs, hXD⟩ := exists_reading_of_exchange_dotted hN hD hD' hde ha hex hm hm'
    obtain ⟨N₃, -, hs', hmap⟩ :=
      exists_isLevelMap_of_isIsotopic hX hN' hXD hD' (KirbyDiagram.isIsotopic_refl D')
    exact ⟨X, X, N₃, hs, hX, hX, .inl rfl, hs', hmap⟩
  · obtain ⟨N₁, N₂, X, hs, h₁, h₂, hsl, hX, hs₂, hXD⟩ :=
      exists_slide_of_exchange_framed hN hD hD' hde (fun hi => ha (hia hi)) ha hex hm hm'
    obtain ⟨N₃, -, hs', hmap⟩ :=
      exists_isLevelMap_of_isIsotopic hX hN' hXD hD' (KirbyDiagram.isIsotopic_refl D')
    exact ⟨N₁, N₂, N₃, hs, h₁, h₂, .inr (.inl hsl), hs₂.trans _ _ _ hs', hmap⟩

end HandleCalculus

end
